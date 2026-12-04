-- Prove2me | solution 1 for GlobalTheory.CompHt.imageIdeal_eq_coneIdeal_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:17:30.3985+00:00
-- url     : https://prove2.me/submissions/17458fad-c724-454c-be35-41757e16baad

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_38.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageIdealEqConeIdealOfGeneric
import Theorems.hex_3c.hex_f7.Thm_GlobalTheory_CompHt_form_eq_zero_of_generic
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_Adelic_LinSys_baseHom_ptOver
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Adelic_LinSys_isHomogeneous_imageIdeal
import Theorems.hex_ed.hex_b2.Thm_GlobalTheory_Adelic_LinSys_mem_imageIdeal_iff
import Theorems.hex_3e.hex_98.Thm_GlobalTheory_Adelic_LinSys_powVal_form
import Theorems.hex_06.hex_d7.Thm_GlobalTheory_Adelic_LinSys_powVal_ne_zero_iff
import Theorems.hex_09.hex_a0.Thm_GlobalTheory_CompHt_coneIdeal_smul
import Theorems.hex_d6.hex_81.Thm_GlobalTheory_CompHt_isHomogeneous_coneIdeal
import Theorems.hex_cf.hex_66.Thm_GlobalTheory_CompHt_mem_coneIdeal_of_isHomogeneous
import Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
open AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G GlobalTheory.Twist GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompHt
theorem _root_.solution (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (S : LinSys K)
    [IsIntegral S.Y] (x : S.Pt Ω) (hx : IsGenericPoint (ptOf x.1) Set.univ) (a : Ω) (y : Fin S.N → Ω) (ha : a ≠ 0)
    (h : S.coords x.1 = a • y) : S.imageIdeal = coneIdeal K y := by
  rw [← coneIdeal_smul ha y, ← h]
  have key : ∀ {d : ℕ} {g : MvPolynomial (Fin S.N) K} (_ : g.IsHomogeneous d),
      g ∈ S.imageIdeal ↔ g ∈ coneIdeal K (S.coords x.1) := fun {d g} hg => by
    rw [mem_coneIdeal_of_isHomogeneous _ hg, aeval_def,
      ← congrArg (fun φ => eval₂ φ (S.coords x.1) g) (LinSys.baseHom_ptOver x)]
    refine ⟨S.eval₂_coords_eq_zero x.1, fun h0 => (S.mem_imageIdeal_iff hg).2
      (form_eq_zero_of_generic S hx hg fun hm => ?_)⟩
    exact (S.powVal_ne_zero_iff x.1 _).2 hm ((S.powVal_form x.1 hg).trans h0)
  ext g
  rw [S.isHomogeneous_imageIdeal.mem_iff, (isHomogeneous_coneIdeal (K := K) (S.coords x.1)).mem_iff]
  exact forall_congr' fun d => key (DirectSum.decompose (homogeneousSubmodule (Fin S.N) K) g d).2
end GlobalTheory.CompHt
