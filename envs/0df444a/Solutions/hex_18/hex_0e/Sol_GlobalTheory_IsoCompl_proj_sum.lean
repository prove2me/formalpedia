-- Prove2me | solution 1 for GlobalTheory.IsoCompl.proj_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:45.540404+00:00
-- url     : https://prove2.me/submissions/be742458-01fc-46c6-97c6-f45a7f3d2bce

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_06.hex_71.Thm_GlobalTheory_IsoCompl_sandwich_single_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
theorem solution {E R : Type} [Field E] [CommRing R] {w v : ℕ} (ι : E →+* R) (f : Matrix (Fin w) (Fin w) E)
    (g : Matrix (Fin v) (Fin v) E) (x : Matrix (Fin w) (Fin v) R) (hfx : f.map ι * x * g.map ι = 0) (p : Fin w) (q : Fin v) :
    ∑ pq' : Fin w × Fin v, ι ((Matrix.single pq'.1 pq'.2 (1 : E) - f * Matrix.single pq'.1 pq'.2 (1 : E) * g) p q) *
      x pq'.1 pq'.2 = x p q := by
  have h2 := congrFun (congrFun hfx p) q
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, Finset.sum_mul] at h2
  simp only [Matrix.sub_apply, sandwich_single_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type,
    map_mul]
  have h3 : ∑ p' : Fin w, ∑ q' : Fin v, ι (Matrix.single p' q' (1 : E) p q) * x p' q' = x p q := by
    simp only [Matrix.single_apply, ite_and, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Fintype.sum_eq_single p (fun p' hp' => by simp [hp']), Fintype.sum_eq_single q (fun q' hq' => by simp [hq'])]
    simp
  rw [h3, Finset.sum_comm, sub_eq_self]
  rw [← h2]
  exact Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun p' _ => by ring
