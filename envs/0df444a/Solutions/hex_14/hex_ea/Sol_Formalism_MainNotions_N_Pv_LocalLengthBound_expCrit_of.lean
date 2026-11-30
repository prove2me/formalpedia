-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.expCrit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:32.841596+00:00
-- url     : https://prove2.me/submissions/3c54c424-b380-48e7-b0ed-0ede48a65442

import Mathlib
import Definitions.hex_0d.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepPhiCmp
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
import Definitions.hex_b3.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpCritPOf
import Theorems.hex_e1.hex_e5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expCritP_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_40.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expCritN_of
import Theorems.hex_c2.hex_cc.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_gam__of_tie_c6f36f3cd738


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O]
    [Algebra Zl Ai] {RW : Type} [CommRing RW] [Algebra O RW] {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW}
    {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] [IsDomain O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (hinj : Function.Injective (algebraMap O LL))
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (hFr : IsFractionRing O LL)
    (h1 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFree W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL)
    (hB : Formalism.MainNotions.RamifiedCoefficientChains.Sh.BasTool W) (C : CmpTie W E ιdR p1 tS zS)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} (h4W : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt) (hΔ : PtTrans W) :
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.ExpCrit W := by
  intro hA T hT i ζ hζ x d hDL hd
  have hs : W.s = 1 := hA.2.1
  have hfin : Module.finrank K₀ K = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId K₀ K) hA.1).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have hring : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W := (((h9 T hT) hs hA.2.2).2.2 hfin).1
  exact ⟨expCritN_of W hA inferInstance hFr h1 h3 h4 h5 hD hring (gamΔ_of_tie W C) hΔ T hT i ζ hζ
      x d hDL hd,
    expCritP_of W hA hinj hlm hFr h3 h4 h9 hD hB C h4W T hT i ζ hζ x d hDL hd⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound
