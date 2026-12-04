-- Prove2me | Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:46:34.972034+00:00
-- url     : https://prove2.me/theorems/abde4393-1172-536f-9169-f17a486521e0
-- title:
--   Input Exists Of Member Exists
-- statement:
--   Definitions and structural lemmas for Input Exists Of Member Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InputExistsOfMemberExists.lean

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.CuspFamilyCompare
section Pairing
variable {E : Type} [Field E] [NumberField E] {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
end Pairing
section Tangent
open GlobalTheory.ArcQ GlobalTheory.TorusTangent ReciprocityTheory.ChartRestriction.G.DVR
variable {K : Type} [Field K] {D₀ : Out.DegPre K}
variable [NumberField K]
end Tangent
section Exponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) {X : Type} [AddCommGroup X]
  [Module (𝓞 E) X] {g : ℕ} {ξ : Module.Dual ℤ X} {be : LinearMap.BilinForm ℤ X}
end Exponents
section Fibre
variable {K : Type} [Field K]
variable [NumberField K] {D₀ : Out.DegPre K}
end Fibre
variable {D : D7} {T : Core D} {j : ℕ}
section Family
variable {n' : ℕ} {La c₁ : ℝ}
abbrev withFibre (o : MonomialNorms.CMObj T j) (x : KeyIn o.fld) (φ : x.P.A.left ⟶ o.abB.A.left) : MonomialNorms.CMObj T j :=
  letI := T.Q.H.starRing
  LamObj.mk o.K₁ o.B o.oa o.AΨ o.oaΨ o.A' o.oa' o.φΨ o.φ' o.hΨ o.h' x o.xΨ o.x' φ o.φΨg o.φ'g o.τΨ o.τ' o.ℓΨ o.ℓ' o.Tl
    o.LamL
end Family
section Comparison₂
variable {σ : T.Q.c.F →+* ℂ} {k : (T.U j σ).Comp} {x : ((T.U j σ).X k).dom} {ξ : Fin D.R.r → D.host.E}
  {ν : ((T.U j σ).X k).Ψ → ℝ} {lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E}
end Comparison₂
section Claims
def HasMember (n' : ℕ) (La c₁ : ℝ) (Wp : ValuationSubring ℂ) (Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype)
    {σ : T.Q.c.F →+* ℂ} (k : (T.U j σ).Comp) (x : ((T.U j σ).X k).dom) (ξ : Fin D.R.r → D.host.E)
    (ν : ((T.U j σ).X k).Ψ → ℝ) (lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E) : Prop :=
  letI := T.Q.H.starRing
  ∃ (o : SemisimplePairingSeparation.CMObj (T.Q.Dw j) T.Q.c) (d : ArcDatumAt T j o.K₁) (ψ : _) (ξ' : _) (χ₀ : _) (σ₁ : _),
    (⟨d.Wp, d.Y⟩ : Σ W : ValuationSubring ℂ, Model (T.Q.Xo j) T.Q.c (T.Q.c.V W).subtype) = ⟨Wp, Y⟩ ∧
    (∀ mu, SemisimplePairingSeparation.BuiltFrom n' La c₁ o { d with «μ» := mu } ψ ξ' χ₀) ∧
    SemisimplePairingSeparation.TiedAt D.host.AA (T.U j σ) k x ξ ν lam o d.a ψ ξ' χ₀ σ₁
variable {n' : ℕ} {La c₁ : ℝ} {Wp : ValuationSubring ℂ} {Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype}
  {σ : T.Q.c.F →+* ℂ} {k : (T.U j σ).Comp} {x : ((T.U j σ).X k).dom} {ξ : Fin D.R.r → D.host.E}
  {ν : ((T.U j σ).X k).Ψ → ℝ} {lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E}
def ModelsExist : Prop :=
  ∀ (D : D7) (T : Core D) (j : ℕ), LawsCore T → InR D j →
    ∃ (Wp : ValuationSubring ℂ) (Y : Model (T.Q.Xo j) T.Q.c (T.Q.c.V Wp).subtype), Y.N4
end Claims
end GlobalTheory.CuspFamilyCompare


