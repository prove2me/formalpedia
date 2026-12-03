-- Prove2me | solution 1 for CrashLocal.ConsNbhd.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T07:40:03.479398+00:00
-- url     : https://prove2.me/submissions/f48fa925-3caa-42bf-9557-f49b53301b5f

import Mathlib
import Definitions.hex_e0.hex_4a.Def_CrashLocal_ConsNbhd_Algorithms
import Definitions.hex_c2.hex_61.Def_CrashLocal_ConsNbhd_Problem

open Classical
open CrashLocal.ConsNbhd
namespace M9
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

theorem checked {W : Type} [Fintype W] (n cID : ℕ) (H : SimpleGraph W)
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

end M9
private theorem closeWalk {V : Type} (G : SimpleGraph V) {x y : V} {k : ℕ} (h : y ∈ gBall G x k) : ∃ w : G.Walk x y, w.length ≤ k := by
  change G.edist x y ≤ (k:ℕ∞) at h; obtain ⟨w,eq⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) h); exact ⟨w,by rw [← eq] at h; exact_mod_cast h⟩

section
variable {W : Type} (G : SimpleGraph W) (id : W → ℕ) (X : Set W) (a : Adversary W) (inj : Function.Injective id)
private def firstF (r : ℕ) (v : W) := informed G id X a r v ∧ ∀ i<r, ¬informed G id X a i v
include inj in
private theorem firstSeq {r v} (h : firstF G id X a r v) : ∃ p : ℕ → W, ∀ i≤r, firstF G id X a i (p i) ∧ G.Reachable (p i) v := by
  induction r generalizing v with
  | zero => refine ⟨fun _ => v,fun i hi => ?_⟩; obtain rfl : i=0 := by omega
            exact ⟨h,.refl v⟩
  | succ r ih =>
    obtain ⟨av,old⟩ := (M9.floodStep G id X a inj r v).mp h.1
    obtain ⟨u,uv,_,hu⟩ := old.resolve_left (h.2 r (Nat.lt_succ_self _)); have au := M9.knowsLive G id X a hu
    have fu : firstF G id X a r u := ⟨hu,fun i ir hi => h.2 (i+1) (by omega) ((M9.floodStep G id X a inj i v).mpr ⟨M9.aliveEarlier a av (by omega),Or.inr ⟨u,uv,fun e => (Nat.lt_irrefl _ ((M9.aliveEarlier a au ir) _ e)).elim,hi⟩⟩)⟩
    obtain ⟨p,all⟩ := ih fu; refine ⟨fun i => if i≤r then p i else v,fun i hi => ?_⟩
    by_cases small : i≤r
    · simp only [small,if_true]; exact ⟨(all i small).1,(all i small).2.trans uv.reachable⟩
    · obtain rfl : i=r+1 := by omega
      simp only [small,if_false]; exact ⟨h,.refl _⟩
include inj in
private theorem walkSend {i u v} (h : informed G id X a i u) (p : G.Walk u v) (surv : ∀ z ∈ p.support, z ∈ a.survivors) : informed G id X a (i+p.length) v := by
  induction p generalizing i with
  | nil => exact h
  | @cons u z v e p ih =>
    have au := M9.survivesLive a (surv u (by simp)) (i+1); have az := M9.survivesLive a (surv z (by simp [p.start_mem_support])) (i+1)
    have step := (M9.floodStep G id X a inj i z).mpr ⟨az,Or.inr ⟨u,e,fun he => (Nat.lt_irrefl _ (au _ he)).elim,h⟩⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih step (fun w hw => surv w (by simp [hw]))
end
private theorem prefixToBorder {W : Type} (G : SimpleGraph W) (S : Set W) {v z} (p : G.Walk z v) (hz : z ∈ S) :
    ∃ b, (b=v ∨ ∃ w ∉ S,G.Adj w b) ∧ ∃ q : G.Walk z b, q.length ≤ p.length ∧ ∀ w ∈ q.support, w ∈ S := by
  classical
  induction p with
  | nil => exact ⟨_,Or.inl rfl,.nil,le_rfl,by simpa using hz⟩
  | @cons u w v e p ih =>
    by_cases hw : w ∈ S
    · obtain ⟨b,hub,q,len,good⟩ := ih hw
      exact ⟨b,hub,.cons e q,by simpa using len,by simpa using And.intro hz good⟩
    · exact ⟨u,Or.inr ⟨w,hw,e.symm⟩,.nil,by simp,by simpa using hz⟩
private theorem countTimes {W : Type} [Fintype W] (r D : ℕ) (B : Finset W) (p : Fin (r+1) → W) (mem : ∀ i,p i ∈ B)
    (spread : ∀ i j, p i = p j → j.val ≤ i.val + 2*D) : r+1 ≤ B.card*(2*D+1) := by
  classical
  let code (i : Fin (r+1)) : B × Fin (2*D+1) := (⟨p i,mem i⟩,⟨i.val%(2*D+1),Nat.mod_lt _ (by omega)⟩)
  have inj : Function.Injective code := by
    intro i j h; have same : p i=p j := congrArg (fun q : B × Fin (2*D+1) => q.1.val) h
    have mod : Nat.ModEq (2*D+1) i.val j.val := congrArg (fun q : B × Fin (2*D+1) => q.2.val) h
    have h1 := spread i j same; have h2 := spread j i same.symm; apply Fin.ext; apply mod.eq_of_abs_lt; rw [abs_lt]; constructor <;> omega
  simpa using Fintype.card_le_of_injective code inj

theorem solution : ∃ C : ℕ, ∀ {W : Type} [Fintype W] (n cID : ℕ)
    (H : SimpleGraph W) (id : W → ℕ), StandingGraph n cID id →
    ∀ (X : Set W) (Δ D f : ℕ), 2 ≤ Δ → 1 ≤ D → 1 ≤ f → MaxDegLe H Δ →
    (∀ u w, H.Reachable u w → w ∈ gBall H u D) →
    ∀ adv : Adversary W, adv.crashCount ≤ f →
      (∀ v ∈ adv.survivors, v ∉ X → (∃ r, informed H id X adv r v) →
        informed H id X adv (C * D * Δ * f) v) ∧
      (∀ u ∈ adv.survivors, ∀ w ∈ adv.survivors, ReachIn H adv.survivors u w →
        (informed H id X adv (C * D * Δ * f) u ∧ informed H id X adv (C * D * Δ * f) w) ∨
        (∀ r, ¬ informed H id X adv r u ∧ ¬ informed H id X adv r w)) := by
  classical
  refine ⟨9,?_⟩; intro W _ n cID H id hg X Δ D f hd hD hf degree diam a faults
  let N := 9*D*Δ*f
  let S := a.survivors
  let F := (Sᶜ).toFinset
  let adj (u : W) := (H.neighborSet u).toFinset
  have fmem (u : W) : u ∈ F ↔ u ∉ S := by simp [F]
  have fsize : F.card ≤ f := by simpa [F,S,Adversary.survivors,Adversary.crashCount,Set.ncard_eq_toFinset_card'] using faults
  have deg (u : W) : (adj u).card ≤ Δ := by simpa [adj,Set.ncard_eq_toFinset_card'] using degree u
  have keep {i k v} (h : informed H id X a i v) (ik : i≤k) (hv : v ∈ S) : informed H id X a k v := by
    induction k,ik using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (M9.floodStep H id X a hg.2.1 k v).mpr ⟨M9.survivesLive a hv _,Or.inl ih⟩
  have bound {v r} (fv : firstF H id X a r v) : r ≤ N := by
    obtain ⟨p,all⟩ := firstSeq H id X a hg.2.1 fv
    let B := insert v (F ∪ F.biUnion adj)
    have cardB : B.card ≤ 1+f+f*Δ := by
      have h1 := Finset.card_insert_le v (F ∪ F.biUnion adj); have h2 := Finset.card_union_le F (F.biUnion adj); have h3 := Finset.card_biUnion_le (s:=F) (t:=adj)
      have h4 := Finset.sum_le_sum (s:=F) (fun i _ => deg i); simp only [Finset.sum_const,nsmul_eq_mul] at h4
      have cap : (F.biUnion adj).card ≤ f*Δ := h3.trans (h4.trans (Nat.mul_le_mul_right Δ fsize))
      dsimp only [B]; omega
    let cluster (i : Fin (r+1)) (b : W) := (p i = b ∧ b ∉ S) ∨ ∃ q : H.Walk (p i) b, q.length ≤ D ∧ ∀ z ∈ q.support, z ∈ S
    have chooseB (i : Fin (r+1)) : ∃ b ∈ B, cluster i b := by
      by_cases live : p i ∈ S
      · obtain ⟨w,len⟩ := closeWalk H (diam _ _ (all i (by omega)).2)
        obtain ⟨b,good,q,le,inside⟩ := prefixToBorder H S w live
        refine ⟨b,?_,Or.inr ⟨q,le.trans len,inside⟩⟩
        rcases good with rfl|⟨z,hz,zb⟩; exact Finset.mem_insert_self ..; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,(fmem _).mpr hz,by simpa [adj] using zb⟩))
      · exact ⟨p i,Finset.mem_insert_of_mem (Finset.mem_union_left _ ((fmem _).mpr live)),Or.inl ⟨rfl,live⟩⟩
    choose center hc hc' using chooseB
    have idx (i j : Fin (r+1)) (same : center i = center j) : j.val ≤ i.val+2*D := by
      have fi := (all i (by omega)).1; have fj := (all j (by omega)).1
      have ci := hc' i; have cj := hc' j; unfold cluster at ci cj; rw [same] at ci
      rcases ci with ⟨ei,dead⟩|⟨qi,li,livei⟩ <;> rcases cj with ⟨ej,dead'⟩|⟨qj,lj,livej⟩
      · by_contra! late; exact fj.2 i (by omega) (ei.trans ej.symm ▸ fi.1)
      · exact (dead (livej _ qj.end_mem_support)).elim
      · exact (dead' (livei _ qi.end_mem_support)).elim
      · have mid := walkSend H id X a hg.2.1 fi.1 qi livei; have got := walkSend H id X a hg.2.1 mid qj.reverse (fun z hz => livej z (by simpa using hz))
        by_contra! late; apply fj.2 _ _ got; simp; omega
    have counted := countTimes r D B center hc idx
    have one : 1 ≤ f*Δ := Nat.mul_pos hf (by omega); have f' : f ≤ f*Δ := by simpa using Nat.mul_le_mul_left f (show 1 ≤ Δ by omega)
    have cb : B.card ≤ 3*(f*Δ) := by omega
    have bound := Nat.mul_le_mul cb (show 2*D+1 ≤ 3*D by omega); dsimp [N]; nlinarith only [bound,counted]
  have deadline {v} (hv : v ∈ S) (h : ∃ r, informed H id X a r v) : informed H id X a N v := keep (Nat.find_spec h) (bound ⟨Nat.find_spec h,fun i hi => Nat.find_min h hi⟩) hv
  refine ⟨fun v hv _ h => deadline hv h,?_⟩; intro u hu v hv reach; obtain ⟨p,live⟩ := reach
  by_cases any : ∃ r, informed H id X a r u
  · obtain ⟨r,hit⟩ := any; exact Or.inl ⟨deadline hu ⟨_,hit⟩,deadline hv ⟨_,walkSend H id X a hg.2.1 hit p live⟩⟩
  · exact Or.inr fun r => ⟨fun h => any ⟨_,h⟩,fun h => any ⟨_,walkSend H id X a hg.2.1 h p.reverse (fun z hz => live z (by simpa using hz))⟩⟩

