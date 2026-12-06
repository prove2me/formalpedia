-- Prove2me | solution 1 for ssc_set_cover_sparsification_workflow
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:23.574084+00:00
-- url     : https://prove2.me/submissions/798b6ef7-569c-48a2-9765-f7bbfdddcdbc

import Definitions.hex_d6.hex_be.Def_SscCoverStream
import Theorems.hex_c1.hex_ae.Thm_ssc_cover_stream_family
import Theorems.hex_e3.hex_11.Thm_ssc_cover_membership_workflow

open Ssc Ssc.D1 Ssc.WordCode Ssc.TapeTask

theorem solution (V : TapeTask.Program) (v : ℕ) (alu : BinaryMagnitude.Sound) :
    ∃e,∀{n m k ell q B cost : ℕ} (sets : Fin m→Finset (Fin n)) (env seed : List Bool)
      (f : FamilyFold.Update m) (valid : List Bool→Prop),
      2≤B → (CoverQueryTask.context sets).length≤B → env.length≤B → n≤B → m≤B → ell≤B → q≤B →
      (∀j,(sets j).card≤k) → 0<cost → valid seed → (∀a,valid a → a.length≤B) →
      let G := small (CoverStream.family sets) ell
      (∀C∈CoverStream.instances sets ell q,∀a,valid a → valid (f a C) ∧
        Executes V v B cost (threeWords env (SetMask.write C) a) (threeWords env (SetMask.write C) (f a C))) →
      let cfg := CoverStream.config sets ell q env
      let out := (CoverStream.instances sets ell q).foldl f seed
      Executes (SparseFold.program (CanonicalTask.test alu) V alu) e B (G.card^2*2^(k*ell)+G.card*cost)
        (threeWords cfg (SetMask.write (∅:Finset (Fin m))) seed) (threeWords cfg [] out) ∧ valid out := by
  obtain ⟨d,member⟩ := ssc_cover_membership_workflow alu
  obtain ⟨e,stream⟩ := SparseFold.run (CanonicalTask.test alu) V d v alu
  refine ⟨e,?_⟩
  intro n m k ell q B cost sets env seed f valid big ctxFit envFit hn hm hel hq arity positive ok fits G visitor cfg out
  let ctx := CoverQueryTask.context sets
  let F := CoverStream.family sets
  obtain ⟨down,empty,_⟩ := ssc_cover_stream_family sets
  have oracle : CursorTask.Oracle (CanonicalTask.test alu) d B (2^(k*ell)) ctx F ell := by
    intro T small_
    have run := member sets T B big hn hm
    have bound := Nat.pow_le_pow_right (by decide : 1≤2) (CoverStream.unionBound sets T small_ arity)
    rw [CoverStream.passes]
    exact weaken run (by omega) le_rfl bound
  have all_ := FamilyCursor.allMembers G (FamilyCursor.smallDown F ell down)
  apply stream ctx env seed F ell q f valid big ctxFit envFit hm hel hq (Nat.two_pow_pos _) positive down empty ok fits oracle
  intro X hx a ha
  have inList : X∈FamilyCursor.stream G := List.mem_toFinset.mp (by rw [all_.1]; exact hx)
  exact visitor _ (List.mem_map.mpr ⟨X,inList,rfl⟩) a ha
