-- Prove2me | solution 1 for GlobalTheory.RatDuality.cup_H1_flip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:56.879141+00:00
-- url     : https://prove2.me/submissions/77d4b72d-20b3-4beb-bf0d-7d8599ea32c4

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_79.hex_cd.Thm_GlobalTheory_RatDuality_cupH11_add_flip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
variable {R : Type*} [CommRing R] {G : Type*} [Group G] [TopologicalSpace G]
  {M M' P : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [AddCommGroup M'] [Module R M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul R M'] [AddCommGroup P] [Module R P]
  [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousConstSMul R P]
namespace GlobalTheory.RatDuality
theorem _root_.solution (rho : Representation R G M) (rho' : Representation R G M')
    (rhoP : Representation R G P) (b : M →ₗ[R] M' →ₗ[R] P)
    (hb : Continuous fun p : M × M' => b p.1 p.2)
    (hbe : ∀ g x y, b (rho g x) (rho' g y) = rhoP g (b x y))
    (hb' : Continuous fun p : M' × M => b.flip p.1 p.2)
    (hbe' : ∀ g y x, b.flip (rho' g y) (rho g x) = rhoP g (b.flip y x))
    (hrho : ContAction rho) (hrho' : ContAction rho') (x : H1 rho) (y : H1 rho')
    (h : cupProductH1H1 rho rho' rhoP b hb hbe hrho' x y = 0) :
    cupProductH1H1 rho' rho rhoP b.flip hb' hbe' hrho y x = 0 := by
  have e := cupH11_add_flip rho rho' rhoP b hb hbe hb' hbe' hrho hrho' x y
  rwa [h, zero_add] at e
end GlobalTheory.RatDuality
