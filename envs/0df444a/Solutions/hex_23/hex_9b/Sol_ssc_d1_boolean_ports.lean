-- Prove2me | solution 1 for ssc_d1_boolean_ports
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.831629+00:00
-- url     : https://prove2.me/submissions/cfc77bae-3c07-4fba-8367-c4a9a04a5f71

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Mathlib.Data.List.FinRange
private theorem groupPorts {e n : ℕ} (endpoint : Fin e → Fin n) :
    ((List.finRange n).flatMap (fun v =>
      (List.finRange e).filter (fun i => decide (endpoint i = v)))).Perm (List.finRange e) := by
  let ports := fun v : Fin n => (List.finRange e).filter (fun i => decide (endpoint i = v))
  have mem (i : Fin e) (v : Fin n) : i ∈ ports v ↔ endpoint i = v := by simp [ports]
  have unique : ((List.finRange n).flatMap ports).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun v _ => (List.nodup_finRange e).filter _, ?_⟩
    apply (List.nodup_finRange n).imp
    intro a b hab i hi j hj hij
    exact hab (((mem i a).mp hi).symm.trans ((congrArg endpoint hij).trans ((mem j b).mp hj)))
  apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange e)).mpr
  intro i
  exact iff_of_true (List.mem_flatMap.mpr ⟨endpoint i, List.mem_finRange _, (mem _ _).mpr rfl⟩)
    (List.mem_finRange _)

theorem solution {l r e : ℕ} (s prec C b : ℕ) (G : Ssc.Network l r e)
    (hs : 2 ≤ s) (hp : 1 ≤ prec) (hpC : prec ≤ C*s) (he : e ≤ C*s)
    (hv : l+r ≤ (s+2)^b)
    (hl : ∀ v, (Ssc.leftEdges G v).length ≤ ⌈(s : ℝ)^(9/10:ℝ)⌉₊)
    (hr : ∀ v, (Ssc.rightEdges G v).length ≤ ⌈(s : ℝ)^(9/10:ℝ)⌉₊) :
    Ssc.D1.Admissible C b (Ssc.D1.booleanLift s prec G) := by
  refine ⟨hs,hp,hpC,Nat.le_refl 1,le_trans hp hpC,he,hv,
    groupPorts (fun i => (G.endpoints i).1), groupPorts (fun i => (G.endpoints i).2), ?_⟩
  rintro (v | v)
  · exact hl v
  · exact hr v
