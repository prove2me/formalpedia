-- Prove2me | solution 1 for CrashLocal.ConsNbhd.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T06:42:59.30715+00:00
-- url     : https://prove2.me/submissions/9c98110b-295f-497c-a204-0401c7803546

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
section
variable {V L O : Type} (G : SimpleGraph V) (id : V → ℕ) (lab : V → L) (P : NodeProgram L O) (a : Adversary V)
private theorem live_cfg (t : ℕ) (v : V) : (∃ s, config G id lab P a t v = some s) ↔ a.alive t v := by
  classical
  induction t with
  | zero => by_cases h : a.crashTime v = some 0
            · simp [config,h,Adversary.alive]
            · simp [config,h,Adversary.alive]; intro s hs; cases s <;> simp_all
  | succ t ih =>
    have step : a.alive (t+1) v ↔ a.crashTime v ≠ some (t+1) ∧ a.alive t v := by
      unfold Adversary.alive; constructor
      · intro h; exact ⟨fun e => (Nat.lt_irrefl _ (h _ e)),fun s hs => Nat.lt_trans (Nat.lt_succ_self _) (h _ hs)⟩
      · rintro ⟨ne,h⟩ s e; have := h s e; by_contra! hh; exact ne (by convert e using 2 <;> omega)
    rw [step,← ih]; by_cases h : a.crashTime v = some (t+1) <;> simp [config,h]
end

section
variable {W : Type} (H : SimpleGraph W) (id : W → ℕ) (X : Set W) (adv : Adversary W)
private theorem aliveEarlier {i j} {w : W} (h : adv.alive j w) (ij : i ≤ j) : adv.alive i w := fun s e => lt_of_le_of_lt ij (h s e)
private theorem knowsLive {r w} (h : informed H id X adv r w) : adv.alive r w := (live_cfg H id _ flood adv r w).mp ⟨true,h⟩
private theorem survivesLive {w : W} (hw : w ∈ adv.survivors) (r) : adv.alive r w := by intro s e; change adv.crashTime w = none at hw; simp [hw] at e
private theorem startKnow {w} (h : informed H id X adv 0 w) : w ∈ X := by
  classical
  by_contra no; by_cases e : adv.crashTime w = some 0 <;> simp [informed,config,flood,no,e] at h
private theorem floodStep (inj : Function.Injective id) (r : ℕ) (v : W) :
    informed H id X adv (r+1) v ↔ adv.alive (r+1) v ∧ (informed H id X adv r v ∨
      ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u) := by
  classical
  let c := config H id (fun w => decide (w ∈ X)) flood adv r
  have msg (u) : msgFrom H id flood adv c (r+1) u v = some true ↔ H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold msgFrom; by_cases e : H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v)
    · simp [e,e.1,e.2,flood,c,informed]
    · simp [e]; tauto
  have messages : (∃ i, inbox H id flood adv c (r+1) v i = some true) ↔ ∃ u, H.Adj u v ∧ (adv.crashTime u = some (r+1) → adv.delivered u v) ∧ informed H id X adv r u := by
    unfold inbox; constructor
    · rintro ⟨i,hi⟩; split at hi
      next h => exact ⟨h.choose,(msg _).mp hi⟩
      next => contradiction
    · rintro ⟨u,hu⟩; refine ⟨id u,?_⟩; split
      next h => rw [inj h.choose_spec]; exact (msg _).mpr hu
      next h => exact (h ⟨u,rfl⟩).elim
  by_cases alive : adv.alive (r+1) v
  · have ne : adv.crashTime v ≠ some (r+1) := fun e => Nat.lt_irrefl _ (alive _ e)
    obtain ⟨s,hs⟩ := (live_cfg H id _ flood adv r v).mpr (aliveEarlier adv alive (Nat.le_succ _))
    change c v = some s at hs
    change (if adv.crashTime v = some (r+1) then none else (c v).map (fun s => flood.update s (inbox H id flood adv c (r+1) v))) = some true ↔ _
    simp only [ne,if_false,hs,Option.map_some,Option.some.injEq,alive,true_and,← messages]; change _ ↔ c v = some true ∨ _; rw [hs]; cases s <;> simp [flood]
  · exact ⟨fun h => (alive (knowsLive H id X adv h)).elim,fun h => (alive h.1).elim⟩
end

theorem solution {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
    (id : W → ℕ) (hG : StandingGraph n cID id) (X : Set W) (adv : Adversary W) (Lb : ℕ)
    (hL : ∀ a ∈ X, ∀ b (p : H.Walk a b), p.IsPath → p.length ≤ Lb) :
    (∀ w r, Lb ≤ r → informed H id X adv r w → informed H id X adv Lb w) ∧
    (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv Lb u ∧ informed H id X adv Lb w) ∨
      (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) ∧
    (Nonempty W → ∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
      (informed H id X adv (Fintype.card W - 1) u ↔
        informed H id X adv (Fintype.card W - 1) w)) := by
  classical
  let F := informed H id X adv
  have step := floodStep H id X adv hG.2.1
  have keep {t k v} (h : F t v) (tk : t ≤ k) (alive : adv.alive k v) : F k v := by
    induction k,tk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (step k v).mpr ⟨alive,Or.inl (ih (aliveEarlier adv alive (Nat.le_succ _)))⟩
  have send {t u v} (hu : F t u) (uv : H.Adj u v) (au : adv.alive (t+1) u) (av : adv.alive (t+1) v) : F (t+1) v :=
    (step t v).mpr ⟨av, Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ (au _ e)).elim,hu⟩⟩
  let First t v := F t v ∧ ∀ j < t, ¬F j v
  have trail {t v} (h : First t v) : ∃ x ∈ X, ∃ p : H.Walk x v, p.IsPath ∧ p.length = t ∧ ∀ u ∈ p.support, ∃ j ≤ t, F j u := by
    induction t generalizing v with
    | zero => exact ⟨v,startKnow H id X adv h.1,.nil,by simp, rfl,by simpa using h.1⟩
    | succ t ih =>
      obtain ⟨av,hstep⟩ := (step t v).mp h.1
      obtain ⟨u,uv,_,hu⟩ := hstep.resolve_left (h.2 t (Nat.lt_succ_self _))
      have au := knowsLive H id X adv hu
      have firstU : First t u := ⟨hu,fun j jt hj => h.2 (j+1) (by omega) (send hj uv (aliveEarlier adv au jt) (aliveEarlier adv av (by omega)))⟩
      obtain ⟨x,hx,p,path,len,known⟩ := ih firstU
      have fresh : v ∉ p.support := by intro hv; obtain ⟨j,hj,hk⟩ := known v hv; exact h.2 j (by omega) hk
      refine ⟨x,hx,p.concat uv,path.concat fresh uv,by simp [len],?_⟩
      intro w hw; rw [SimpleGraph.Walk.support_concat,List.mem_append] at hw
      rcases hw with old|last
      · obtain ⟨j,hj,hk⟩ := known w old; exact ⟨j,by omega,hk⟩
      · have eq : w = v := by simpa using last
        exact ⟨_,le_rfl,eq.symm ▸ h.1⟩
  have cutoff (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {v r} (br : b ≤ r) (h : F r v) : F b v := by
    have ex : ∃ j, F j v := ⟨r,h⟩
    have first : First (Nat.find ex) v := ⟨Nat.find_spec ex,fun j hj => Nat.find_min ex hj⟩
    obtain ⟨x,hx,p,path,len,_⟩ := trail first
    apply keep first.1 (len ▸ bound x hx v p path) (aliveEarlier adv (knowsLive H id X adv h) br)
  have spread {u v} (r : ℕ) (h : F r u) (p : H.Walk u v) (live : ∀ w ∈ p.support, w ∈ adv.survivors) : ∃ k, r ≤ k ∧ F k v := by
    induction p generalizing r with
    | nil => exact ⟨r,le_rfl,h⟩
    | @cons u y v uy p ih =>
      have rest : ∀ w ∈ p.support, w ∈ adv.survivors := fun w hw => live w (by simp [hw])
      have hy := send h uy (survivesLive adv (live u (by simp)) _) (survivesLive adv (rest y p.start_mem_support) _)
      obtain ⟨k,hk,kh⟩ := ih (r+1) hy rest; exact ⟨k,by omega,kh⟩
  have transfer (b : ℕ) (bound : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ b) {u v} (reach : ReachIn H adv.survivors u v) {r} (h : F r u) : F b v := by
    obtain ⟨p,live⟩ := reach; obtain ⟨k,_,hk⟩ := spread r h p live
    rcases le_total b k with le|le
    · exact cutoff b bound le hk
    · exact keep hk le (survivesLive adv (live v p.end_mem_support) _)
  have back {u v} (h : ReachIn H adv.survivors u v) : ReachIn H adv.survivors v u := by
    obtain ⟨p,live⟩ := h; exact ⟨p.reverse,fun w hw => live w (by simpa using hw)⟩
  refine ⟨fun w r le h => cutoff Lb hL le h,?_,?_⟩
  · intro u hu w hw reach; by_cases h : ∃ r, F r u
    · obtain ⟨r,h⟩ := h; have fw := transfer Lb hL reach h; exact Or.inl ⟨transfer Lb hL (back reach) fw,fw⟩
    · exact Or.inr (fun r => ⟨fun hr => h ⟨r,hr⟩,fun hr => h ⟨_,transfer Lb hL (back reach) hr⟩⟩)
  · intro _ u hu w hw reach
    have cb : ∀ x ∈ X, ∀ v (p : H.Walk x v), p.IsPath → p.length ≤ Fintype.card W - 1 := by
      intro x _ v p path; have := path.length_lt; omega
    exact ⟨transfer _ cb reach,transfer _ cb (back reach)⟩
