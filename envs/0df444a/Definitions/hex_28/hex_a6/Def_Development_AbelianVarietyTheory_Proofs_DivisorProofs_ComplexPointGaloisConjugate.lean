-- Prove2me | Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointGaloisConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointGaloisConjugate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:35:58.591988+00:00
-- url     : https://prove2.me/theorems/28a63fa3-9eec-565a-8948-8b7815af1253
-- title:
--   Complex Point Galois Conjugate
-- statement:
--   Definitions and structural lemmas for Complex Point Galois Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointGaloisConjugate.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondence
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_ec.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualEq
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Theorems.hex_c9.hex_97.Thm_GlobalTheory_Published_SemiAbelianHomExtension_of_isGrpPullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConjTransport
theorem grpMor_of_pull {R R' : Type} [CommRing R] [CommRing R'] (σ : R →+* R') {A : Over (Sp R)} [GrpObj A]
    {A' : Over (Sp R')} [GrpObj A'] {φ : A'.left ⟶ A.left} (h : IsGrpPullback A' A (spMap σ) φ) :
    GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) A' σ (spMap σ) φ :=
  GrpMor.of_isGrpPullback (isDPMorphism_of_eq_bot _ rfl _ _) (by rw [Category.comp_id, Category.id_comp]) h
end GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
end GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
end GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)}
end GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)}
end GlobalTheory.ConjTransport
namespace GlobalTheory.ConjTransport
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)}
end GlobalTheory.ConjTransport


