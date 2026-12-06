-- Prove2me | solution 2 for GlobalTheory.TwistFactorCompare.frameRel_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:30.768489+00:00
-- url     : https://prove2.me/submissions/720d73de-691e-4a2b-8174-773d5851863b

import Mathlib
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Theorems.hex_13.hex_7c.Thm_GlobalTheory_TwistFactorCompare_constTwist_iff
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_TwistFactorCompare_base_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistFactorCompare
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {R i}
namespace GlobalTheory.TwistFactorCompare
theorem _root_.solution (hv : R.thP_vP) {cx : T0 → GA D (Wc D i) → ℂ} {κ : ℂ}
    (H : ∀ t, FrameConstantVectors.ConstTwist R i t κ (cx t)) : FrameRel R i cx := fun t =>
  ⟨1, ⟨1, one_pos, one_pow _⟩, fun h => by
    rw [(constTwist_iff hv _ _ _).1 (H t) h, smul_smul, ← mul_assoc, mul_comm (cx A.μ0 h), base_eq_one hv (H A.μ0) h,
      map_one]⟩
end GlobalTheory.TwistFactorCompare
