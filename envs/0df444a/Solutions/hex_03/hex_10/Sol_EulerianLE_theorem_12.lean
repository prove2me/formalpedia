-- Prove2me | solution 1 for EulerianLE.theorem_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T01:30:15.679234+00:00
-- url     : https://prove2.me/submissions/a07072b4-d8c7-4a87-8d29-efe18d6b4992
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_18.hex_7f.Def_EulerianLE_ValidConfig
import Theorems.hex_d3.hex_af.Thm_EulerianLE_theorem_8
import Theorems.hex_5c.hex_33.Thm_EulerianLE_lemma_19
import Theorems.hex_12.hex_01.Thm_EulerianLE_lemma_29
import Theorems.hex_a9.hex_ef.Thm_EulerianLE_lemma_36
import Theorems.hex_40.hex_4f.Thm_EulerianLE_corollary_34

namespace EulerianLE

section LocalProjection

variable {G : Network} {Out : G.V → Type} {P : ∀ v, NodeProg (G.deg v) (Out v)}

private lemma completed_step {tag : Tag P} {c next : Config G P} {e : Event G}
    (hs : c.step tag e = some next) {v : G.V} {o : Out v}
    (hc : c.status v = .completed o) : next.status v = .completed o := by
  cases e with
  | wake u =>
      simp only [Config.step] at hs
      split at hs
      · rename_i hu
        split at hs
        · cases hs
          have hvu : v ≠ u := by rintro rfl; rw [hc] at hu; cases hu
          simp [Function.update_of_ne hvu, hc]
        · cases hs
      · cases hs
  | deliver p =>
      simp only [Config.step] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs; exact hc
        · cases hs
  | op u =>
      simp only [Config.step] at hs
      split at hs
      · rename_i s hu
        have hvu : v ≠ u := by rintro rfl; rw [hc] at hu; cases hu
        split at hs
        · cases hs; simp [Function.update_of_ne hvu, hc]
        · cases hs; simp [Function.update_of_ne hvu, hc]
        · cases hs; simp [Function.update_of_ne hvu, hc]
        · split at hs
          · split at hs <;> (cases hs; simp [Function.update_of_ne hvu, hc])
          · split at hs
            · cases hs; simp [Function.update_of_ne hvu, hc]
            · cases hs
      · cases hs

private lemma completed_mono {tag : Tag P} (ρ : Run P tag) {v : G.V} {o : Out v} {t t' : ℕ}
    (hle : t ≤ t') (hc : (ρ.cfg t).status v = .completed o) :
    (ρ.cfg t').status v = .completed o := by
  induction t', hle using Nat.le_induction with
  | base => exact hc
  | succ k _ ih =>
      have hn := ρ.next k
      cases hev : ρ.ev k with
      | none => rw [hev] at hn; rw [hn.1]; exact ih
      | some e => rw [hev] at hn; exact completed_step hn ih

private lemma lstep_completed {deg : ℕ} {O : Type} {Q : NodeProg deg O} {c c' : LConfig Q} {o : O}
    (hs : LStep Q c c') (hc : c.status = .completed o) : c'.status = .completed o := by
  cases hs with
  | wake h => rw [hc] at h; cases h
  | deliver _ _ => exact hc
  | op _ h => simp [LConfig.opStep, hc] at h

private lemma portTerminated_of_completed {deg : ℕ} {O : Type} {Q : NodeProg deg O}
    {c : LConfig Q} {o : O} (hc : c.status = .completed o) (i : Fin deg) :
    PortTerminated Q c i := by
  intro c' hreach c'' hop
  have hc' : c'.status = .completed o := by
    clear hop
    induction hreach with
    | refl => exact hc
    | tail _ hstep ih => exact lstep_completed hstep ih
  simp [LConfig.opStep, hc'] at hop

private lemma lreach_of_run {tag : Tag P} (ρ : Run P tag) (u : G.V) (t : ℕ) :
    ∃ lc : LConfig (P u), LReach (P u) lc ∧
      lc.status = (ρ.cfg t).status u ∧
      lc.queue = (ρ.cfg t).lens u ∧
      (∀ i, lc.sent i = (ρ.cfg t).sent ⟨u, i⟩) ∧
      (∀ i, lc.consumed i = (ρ.cfg t).consumed ⟨u, i⟩) := by
  induction t with
  | zero =>
      refine ⟨LConfig.init (P u), Relation.ReflTransGen.refl, ?_, ?_, ?_, ?_⟩
      · rw [ρ.start]; rfl
      · funext i; rw [ρ.start]; rfl
      · intro i; rw [ρ.start]; rfl
      · intro i; rw [ρ.start]; rfl
  | succ t ih =>
      obtain ⟨lc, hreach, hst, hq, hsent, hcons⟩ := ih
      have hn := ρ.next t
      cases he : ρ.ev t with
      | none =>
          rw [he] at hn
          exact ⟨lc, hreach, by rw [hn.1]; exact hst, by rw [hn.1]; exact hq,
            by intro i; rw [hn.1]; exact hsent i, by intro i; rw [hn.1]; exact hcons i⟩
      | some e =>
          rw [he] at hn
          cases e with
          | wake v =>
              simp only [Config.step] at hn
              split at hn
              · rename_i hvs
                split at hn
                · have hcfg := (Option.some.inj hn).symm
                  rw [hcfg]
                  by_cases huv : u = v
                  · subst huv
                    refine ⟨{ lc with status := .running (P u).init },
                      hreach.tail (LStep.wake lc (hst.trans hvs)), ?_, hq, hsent, hcons⟩
                    simp [Function.update_self]
                  · refine ⟨lc, hreach, ?_, hq, hsent, hcons⟩
                    simp [Function.update_of_ne huv, hst]
                · cases hn
              · cases hn
          | deliver p =>
              simp only [Config.step] at hn
              split at hn
              · cases hn
              · rename_i a tl htp
                split at hn
                · rename_i hquiet
                  have hcfg := (Option.some.inj hn).symm
                  rw [hcfg]
                  by_cases hpu : p.1 = u
                  · rcases p with ⟨v, j⟩
                    dsimp at hpu; subst hpu
                    have henb : lc.enabled = false := by
                      have hqu := hquiet v
                      unfold LConfig.enabled
                      unfold Config.enabled at hqu
                      rw [hst, hq]
                      cases hvs : (ρ.cfg t).status v with
                      | asleep => rfl
                      | completed _ => rfl
                      | running s =>
                          rw [hvs] at hqu
                          dsimp only at hqu ⊢
                          cases hstep : (P v).step s <;> (simp [hstep] at hqu ⊢; try exact hqu)
                    refine ⟨{ lc with queue := Function.update lc.queue j (lc.queue j + 1) },
                      hreach.tail (LStep.deliver lc j henb), hst, ?_, hsent, hcons⟩
                    funext i
                    by_cases hij : i = j
                    · subst hij
                      simp only [Config.lens, Function.update_self, List.length_append,
                        List.length_singleton]
                      rw [hq]; rfl
                    · have hne : (⟨v, i⟩ : G.Port) ≠ ⟨v, j⟩ := by
                        intro h; exact hij (by simpa using h)
                      simp only [Config.lens, Function.update_of_ne hij, Function.update_of_ne hne]
                      rw [hq]; rfl
                  · refine ⟨lc, hreach, hst, ?_, hsent, hcons⟩
                    funext i
                    have hne : (⟨u, i⟩ : G.Port) ≠ p := by
                      intro h; exact hpu (by rw [← h])
                    simp only [Config.lens, Function.update_of_ne hne]
                    rw [hq]; rfl
                · cases hn
          | op v =>
              simp only [Config.step] at hn
              cases hvs : (ρ.cfg t).status v with
              | asleep => rw [hvs] at hn; cases hn
              | completed _ => rw [hvs] at hn; cases hn
              | running s =>
                  rw [hvs] at hn
                  dsimp only at hn
                  by_cases huv : u = v
                  · subst huv
                    have hlcst : lc.status = .running s := hst.trans hvs
                    cases hstep : (P u).step s with
                    | send j n =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        have hop : lc.opStep = some { lc with
                            status := .running n
                            sent := Function.update lc.sent j (lc.sent j + 1) } := by
                          simp [LConfig.opStep, hlcst, hstep]
                        refine ⟨_, hreach.tail (LStep.op lc _ hop), by simp, hq, ?_, hcons⟩
                        intro i
                        by_cases hij : i = j
                        · subst hij; simp [Function.update_self, hsent]
                        · have hne : (⟨u, i⟩ : G.Port) ≠ ⟨u, j⟩ := by
                            intro h; exact hij (by simpa using h)
                          simp [Function.update_of_ne hij, Function.update_of_ne hne, hsent]
                    | tau n =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        have hop : lc.opStep = some { lc with status := .running n } := by
                          simp [LConfig.opStep, hlcst, hstep]
                        exact ⟨_, hreach.tail (LStep.op lc _ hop), by simp, hq, hsent, hcons⟩
                    | complete o =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        have hop : lc.opStep = some { lc with status := .completed o } := by
                          simp [LConfig.opStep, hlcst, hstep]
                        exact ⟨_, hreach.tail (LStep.op lc _ hop), by simp, hq, hsent, hcons⟩
                    | test gs fl sc =>
                        rw [hstep] at hn; dsimp only at hn
                        cases hfire : fireFrom ((ρ.cfg t).lens u) gs 0 with
                        | none =>
                            rw [hfire] at hn; dsimp only at hn
                            cases fl with
                            | none => cases hn
                            | some s' =>
                                dsimp only at hn
                                have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                                have hop : lc.opStep = some { lc with status := .running s' } := by
                                  simp [LConfig.opStep, hlcst, hstep, hq, hfire]
                                exact ⟨_, hreach.tail (LStep.op lc _ hop), by simp, hq, hsent, hcons⟩
                        | some val =>
                            rcases val with ⟨m, g, j⟩
                            rw [hfire] at hn; dsimp only at hn
                            by_cases htake : g.take = true
                            · rw [if_pos htake] at hn
                              have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                              have hop : lc.opStep = some {
                                  status := .running (sc m j)
                                  queue := Function.update lc.queue j (lc.queue j - 1)
                                  sent := lc.sent
                                  consumed := Function.update lc.consumed j (lc.consumed j + 1)
                                  obs := Function.update lc.obs j (max (lc.obs j) (lc.consumed j + max g.need 1)) } := by
                                simp [LConfig.opStep, hlcst, hstep, hq, hfire, htake]
                              refine ⟨_, hreach.tail (LStep.op lc _ hop), by simp, ?_, hsent, ?_⟩
                              · funext i
                                by_cases hij : i = j
                                · subst hij
                                  simp only [Config.lens, Function.update_self, List.length_tail]
                                  rw [hq]; rfl
                                · have hne : (⟨u, i⟩ : G.Port) ≠ ⟨u, j⟩ := by
                                    intro h; exact hij (by simpa using h)
                                  simp only [Config.lens, Function.update_of_ne hij, Function.update_of_ne hne]
                                  rw [hq]; rfl
                              · intro i
                                by_cases hij : i = j
                                · subst hij; simp [Function.update_self, hcons]
                                · have hne : (⟨u, i⟩ : G.Port) ≠ ⟨u, j⟩ := by
                                    intro h; exact hij (by simpa using h)
                                  simp [Function.update_of_ne hij, Function.update_of_ne hne, hcons]
                            · rw [if_neg htake] at hn
                              have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                              have hop : lc.opStep = some {
                                  status := .running (sc m j)
                                  queue := lc.queue
                                  sent := lc.sent
                                  consumed := lc.consumed
                                  obs := Function.update lc.obs j (max (lc.obs j) (lc.consumed j + max g.need 1)) } := by
                                simp [LConfig.opStep, hlcst, hstep, hq, hfire, htake]
                              exact ⟨_, hreach.tail (LStep.op lc _ hop), by simp, hq, hsent, hcons⟩
                  · cases hstep : (P v).step s with
                    | send j n =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        refine ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], hq, ?_, hcons⟩
                        intro i
                        have hne : (⟨u, i⟩ : G.Port) ≠ ⟨v, j⟩ := by
                          intro h; exact huv (congrArg Sigma.fst h)
                        simp [Function.update_of_ne hne, hsent]
                    | tau n =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        exact ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], hq, hsent, hcons⟩
                    | complete o =>
                        rw [hstep] at hn; dsimp only at hn
                        have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                        exact ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], hq, hsent, hcons⟩
                    | test gs fl sc =>
                        rw [hstep] at hn; dsimp only at hn
                        cases hfire : fireFrom ((ρ.cfg t).lens v) gs 0 with
                        | none =>
                            rw [hfire] at hn; dsimp only at hn
                            cases fl with
                            | none => cases hn
                            | some s' =>
                                dsimp only at hn
                                have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                                exact ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], hq, hsent, hcons⟩
                        | some val =>
                            rcases val with ⟨m, g, j⟩
                            rw [hfire] at hn; dsimp only at hn
                            by_cases htake : g.take = true
                            · rw [if_pos htake] at hn
                              have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                              refine ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], ?_, hsent, ?_⟩
                              · funext i
                                have hne : (⟨u, i⟩ : G.Port) ≠ ⟨v, j⟩ := by
                                  intro h; exact huv (congrArg Sigma.fst h)
                                simp only [Config.lens, Function.update_of_ne hne]
                                rw [hq]; rfl
                              · intro i
                                have hne : (⟨u, i⟩ : G.Port) ≠ ⟨v, j⟩ := by
                                  intro h; exact huv (congrArg Sigma.fst h)
                                simp [Function.update_of_ne hne, hcons]
                            · rw [if_neg htake] at hn
                              have hcfg := (Option.some.inj hn).symm; rw [hcfg]
                              exact ⟨lc, hreach, by simp [Function.update_of_ne huv, hst], hq, hsent, hcons⟩

end LocalProjection

section LocalLeader

private lemma flatMap_nodup {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) :
    (π.flatMap fun a => [a.1, a.2]).Nodup :=
  hπ.nodup_iff.2 (List.nodup_finRange deg)

private lemma pair_ne {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) {x : Fin deg × Fin deg}
    (hx : x ∈ π) : x.1 ≠ x.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false] at hnd
  exact hnd.2.1.1.1

private lemma disjoint_of_mem_ne {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x y : Fin deg × Fin deg} (hx : x ∈ π) (hy : y ∈ π) (hxy : x ≠ y) :
    x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hy' : y ∈ l₁ ∨ y ∈ l₂ := by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with h | rfl | h
    · exact Or.inl h
    · exact absurd rfl hxy.symm
    · exact Or.inr h
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
  rcases hy' with h | h
  · have hy1 : y.1 ∈ l₁.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hy2 : y.2 ∈ l₁.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hdisj := hnd.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; exact hdisj y.1 hy1 x.1 (by simp) he.symm
    · intro he; exact hdisj y.2 hy2 x.1 (by simp) he.symm
    · intro he; exact hdisj y.1 hy1 x.2 (by simp) he.symm
    · intro he; exact hdisj y.2 hy2 x.2 (by simp) he.symm
  · have hy1 : y.1 ∈ l₂.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hy2 : y.2 ∈ l₂.flatMap (fun a => [a.1, a.2]) := List.mem_flatMap.2 ⟨y, h, by simp⟩
    have hdisj := hnd.2.1.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; exact hdisj x.1 (by simp) y.1 hy1 he
    · intro he; exact hdisj x.1 (by simp) y.2 hy2 he
    · intro he; exact hdisj x.2 (by simp) y.1 hy1 he
    · intro he; exact hdisj x.2 (by simp) y.2 hy2 he

private lemma otherEnd_fst {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x : Fin deg × Fin deg} (hx : x ∈ π) : otherEnd π x.1 = some x.2 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  unfold otherEnd
  rw [List.findSome?_append]
  have hnone : l₁.findSome? (fun a => if a.1 = x.1 then some a.2 else if a.2 = x.1 then some a.1 else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have ha' : a ∈ l₁ ++ x :: l₂ := List.mem_append_left _ ha
    have hne : a ≠ x := by
      rintro rfl
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2 a.1 (List.mem_flatMap.2 ⟨a, ha, by simp⟩) a.1 (by simp) rfl
    have hd := disjoint_of_mem_ne hπ ha' hx hne
    simp [hd.1, hd.2.2.1]
  rw [hnone, Option.none_or]
  simp

private lemma otherEnd_snd {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π)
    {x : Fin deg × Fin deg} (hx : x ∈ π) : otherEnd π x.2 = some x.1 := by
  have hnd := flatMap_nodup hπ
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  unfold otherEnd
  rw [List.findSome?_append]
  have hnone : l₁.findSome? (fun a => if a.1 = x.2 then some a.2 else if a.2 = x.2 then some a.1 else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have ha' : a ∈ l₁ ++ x :: l₂ := List.mem_append_left _ ha
    have hne : a ≠ x := by
      rintro rfl
      simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
      exact hnd.2.2 a.1 (List.mem_flatMap.2 ⟨a, ha, by simp⟩) a.1 (by simp) rfl
    have hd := disjoint_of_mem_ne hπ ha' hx hne
    simp [hd.2.1, hd.2.2.2]
  rw [hnone, Option.none_or]
  have hne := pair_ne hπ hx
  simp [hne]

private lemma exists_pair_of_pairing {deg : ℕ} {π : Pairs deg} (hπ : IsPairing π) (i : Fin deg) :
    ∃ x ∈ π, x.1 = i ∨ x.2 = i := by
  have hi : i ∈ π.flatMap (fun a => [a.1, a.2]) := hπ.mem_iff.2 (List.mem_finRange i)
  obtain ⟨x, hx, hxi⟩ := List.mem_flatMap.1 hi
  exact ⟨x, hx, by simpa [eq_comm] using hxi⟩

private lemma partner_involutive {G : Network} {pp : ∀ v, Pairs (G.deg v)}
    (hpp : ∀ v, IsPairing (pp v)) : Function.Involutive (partner pp) := by
  intro ⟨u, i⟩
  obtain ⟨x, hx, rfl | rfl⟩ := exists_pair_of_pairing (hpp u) i
  · unfold partner; rw [otherEnd_fst (hpp u) hx]; dsimp; rw [otherEnd_snd (hpp u) hx]
  · unfold partner; rw [otherEnd_snd (hpp u) hx]; dsimp; rw [otherEnd_fst (hpp u) hx]

private lemma partner_fst {G : Network} {pp : ∀ v, Pairs (G.deg v)} (p : G.Port) :
    (partner pp p).1 = p.1 := by
  unfold partner
  cases otherEnd (pp p.1) p.2 <;> rfl

private lemma trailAux_some_of_exists {G : Network} (nr : G.V → Bool)
    (pp : ∀ v, Pairs (G.deg v)) :
    ∀ (n : ℕ) (y : G.Port),
      (∃ k < n, nr ((fun z => G.link (partner pp z))^[k] y).1 = true) →
      ∃ q, (trailAux nr pp n y).2 = some q ∧ nr q.1 = true
  | 0, _, ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  | n + 1, y, ⟨k, hk, hnr⟩ => by
      by_cases h0 : nr y.1 = true
      · exact ⟨y, by simp [trailAux, h0], h0⟩
      · cases k with
        | zero => exact absurd hnr h0
        | succ k' =>
            have hk' : k' < n := Nat.lt_of_succ_lt_succ hk
            rw [Function.iterate_succ_apply] at hnr
            obtain ⟨q, hq, hqnr⟩ := trailAux_some_of_exists nr pp n (G.link (partner pp y)) ⟨k', hk', hnr⟩
            exact ⟨q, by simp [trailAux, h0, hq], hqnr⟩

private lemma exists_hit_of_injective {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Injective f) {y₀ ystar : α} (h : f ystar = y₀) :
    ∃ k < Fintype.card α, f^[k] y₀ = ystar := by
  have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun idx : Fin (Fintype.card α + 1) => f^[idx.val] y₀) hcard
  have haux : ∀ a b : Fin (Fintype.card α + 1), a.val < b.val →
      f^[a.val] y₀ = f^[b.val] y₀ → ∃ k < Fintype.card α, f^[k] y₀ = ystar := by
    intro a b hab hEq
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
    have hklt : k < Fintype.card α := by omega
    have h1 : f^[a.val] y₀ = f^[a.val] (f^[k + 1] y₀) := by
      rw [hEq, hk, ← Function.iterate_add_apply]
      rw [show a.val + k + 1 = a.val + (k + 1) by omega]
    have h2 : y₀ = f^[k + 1] y₀ := (hf.iterate a.val) h1
    rw [Function.iterate_succ_apply'] at h2
    exact ⟨k, hklt, hf (h2.symm.trans h.symm)⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact haux i j hlt heq
  · exact haux j i hgt heq.symm

private lemma exists_localLeader_of_no_counting (G : Network) (hG : G.IsEulerian)
    (ids : G.V → ℕ) (hid : Function.Injective ids) (r : ℕ) (hr₂ : r ≤ IDmax G ids + 1)
    (x : ∀ u, CIO G u) (hx : ValidConfig G ids r x) (hnc : ∀ u, ids u < r) :
    ∃ ℓ : G.V, IsLocalLeader ids r (pairsOf G x) ℓ := by
  let _ : Nonempty G.V := hG.2.1.map Sigma.fst
  obtain ⟨ℓ, _, hℓmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty ids
  have hℓid : ids ℓ = IDmax G ids := hℓmax.symm
  have hℓr : ids ℓ + 1 = r := by
    have := hnc ℓ; omega
  refine ⟨ℓ, hℓr, fun i => ?_⟩
  let pp := pairsOf G x
  have hpp : ∀ u, IsPairing (pp u) := hx.1
  let f : G.Port → G.Port := fun z => G.link (partner pp z)
  have hfinj : Function.Injective f :=
    G.link_involutive.injective.comp (partner_involutive hpp).injective
  have hfstar : f (partner pp ⟨ℓ, i⟩) = G.link ⟨ℓ, i⟩ := by
    change G.link (partner pp (partner pp ⟨ℓ, i⟩)) = G.link ⟨ℓ, i⟩
    rw [partner_involutive hpp]
  obtain ⟨k, hk, hhit⟩ := exists_hit_of_injective hfinj hfstar
  have hnr_hit : decide (NonRelay G ids r (f^[k] (G.link ⟨ℓ, i⟩)).1) = true := by
    rw [hhit, partner_fst]
    simp [NonRelay, hℓr]
  obtain ⟨q, hq, hqnr⟩ := trailAux_some_of_exists
    (fun u => decide (NonRelay G ids r u)) pp (Fintype.card G.Port) (G.link ⟨ℓ, i⟩)
    ⟨k, hk, hnr_hit⟩
  refine ⟨q, hq, ?_⟩
  have hqnon : NonRelay G ids r q.1 := of_decide_eq_true hqnr
  have hqle : ids q.1 ≤ IDmax G ids := Finset.le_sup (f := ids) (Finset.mem_univ q.1)
  have hqeq : ids q.1 = ids ℓ := by
    unfold NonRelay at hqnon
    omega
  exact hid hqeq

end LocalLeader

end EulerianLE

open EulerianLE

theorem solution (G : Network) (hG : G.IsEulerian) (ids : G.V → ℕ)
    (hid : Function.Injective ids) (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r ≤ IDmax G ids + 1) :
    IsComposable (roundAlg G ids r) {x | ValidConfig G ids r x} ∧
    ∀ x, ValidConfig G ids r x → ∀ ρ : Run ((roundAlg G ids r).progs x) (stdTag _), IsFair ρ →
      (∀ p, ∃ t, ∀ t', t ≤ t' → (ρ.cfg t').sent p + (ρ.cfg t').consumed p = 4) ∧
      ((∃ u, r ≤ ids u) → ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y) ∧
      ((∀ u, ids u < r) → ∃ y ℓ, ρ.Outputs y ∧ SuccessfulWith G y ℓ) := by
  have hcount : ∀ x, ValidConfig G ids r x →
      ∀ ρ : Run ((roundAlg G ids r).progs x) (stdTag _), IsFair ρ →
        (∃ u, r ≤ ids u) → ∃ y, ρ.Outputs y ∧ ValidConfig G ids (r + 1) y := by
    intro x hx ρ hρ hc
    by_cases hll : ∃ ℓ, IsLocalLeader ids r (pairsOf G x) ℓ
    · obtain ⟨ℓ, hℓ⟩ := hll
      exact lemma_36 G hG ids hid r hr₁ x hx ρ hρ ℓ hℓ hc
    · exact lemma_29 G hG ids hid r hr₁ x hx ρ hρ hll
  have hnocount : ∀ x, ValidConfig G ids r x →
      ∀ ρ : Run ((roundAlg G ids r).progs x) (stdTag _), IsFair ρ →
        (∀ u, ids u < r) → ∃ y ℓ, ρ.Outputs y ∧ SuccessfulWith G y ℓ := by
    intro x hx ρ hρ hnc
    obtain ⟨ℓ, hℓ⟩ := exists_localLeader_of_no_counting G hG ids hid r hr₂ x hx hnc
    obtain ⟨y, hy, hsuc, _⟩ := corollary_34 G hG ids hid r hr₁ x hx ρ hρ ℓ hℓ hnc
    exact ⟨y, ℓ, hy, hsuc⟩
  have hterm : TerminatesOn (roundAlg G ids r) {x | ValidConfig G ids r x} := by
    intro x hx ρ hρ v
    by_cases hc : ∃ u, r ≤ ids u
    · obtain ⟨y, hy, _⟩ := hcount x hx ρ hρ hc
      exact ⟨y v, hy v⟩
    · have hnc : ∀ u, ids u < r := fun u => not_le.1 (fun h => hc ⟨u, h⟩)
      obtain ⟨y, _, hy, _⟩ := hnocount x hx ρ hρ hnc
      exact ⟨y v, hy v⟩
  have hcomp : IsComposable (roundAlg G ids r) {x | ValidConfig G ids r x} :=
    theorem_8 (roundAlg G ids r) {x | ValidConfig G ids r x} hterm 4
      (fun x hx u => (lemma_19 r hr₁ (ids u) (G.deg u) (x u) (hx.1 u)).1)
      (fun x hx u => (lemma_19 r hr₁ (ids u) (G.deg u) (x u) (hx.1 u)).2.1)
      (fun x hx u => (lemma_19 r hr₁ (ids u) (G.deg u) (x u) (hx.1 u)).2.2)
  refine ⟨hcomp, fun x hx ρ hρ => ⟨?_, hcount x hx ρ hρ, hnocount x hx ρ hρ⟩⟩
  rintro ⟨u, i⟩
  obtain ⟨o, t, ht⟩ := hterm x hx ρ hρ u
  refine ⟨t, fun t' hle => ?_⟩
  have ht' : (ρ.cfg t').status u = .completed o := completed_mono ρ hle ht
  obtain ⟨lc, hreach, hlcst, _, hlcsent, hlccons⟩ := lreach_of_run ρ u t'
  have hpt : PortTerminated ((roundAlg G ids r).progs x u) lc i :=
    portTerminated_of_completed (hlcst.trans ht') i
  have hlc2 := (lemma_19 r hr₁ (ids u) (G.deg u) (x u) (hx.1 u)).2.1 lc hreach i
  rw [← hlcsent i, ← hlccons i]
  exact hlc2.1 hpt
