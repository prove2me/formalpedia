-- Prove2me | solution 2 for GlobalTheory.Poinc.TorUniq.eq_zero_of_forall_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:33:29.98333+00:00
-- url     : https://prove2.me/submissions/acd6adff-6e8e-44a8-b115-b585e4e8fef2

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjectiveClosed
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreePerpLabelKernelWeights
import Definitions.hex_1a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAddNsmul
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TorUniq
attribute [local instance] GlobalTheory.TorusExt.gtGroup
theorem _root_.solution {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : ℕ} (hl : 2 ≤ l)
    (v : X) (h : ∀ n : ℕ, ∃ z : X, v = (l ^ n) • z) : v = 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  apply b.ext_elem
  intro i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  obtain ⟨z, hz⟩ := h (b.repr v i).natAbs
  have hdvd : (l : ℤ) ^ (b.repr v i).natAbs ∣ b.repr v i := by
    refine ⟨b.repr z i, ?_⟩
    conv_lhs => rw [hz]
    simp [map_nsmul, nsmul_eq_mul]
  have hlt : (b.repr v i).natAbs < ((l : ℤ) ^ (b.repr v i).natAbs).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.lt_pow_self (by omega)
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
