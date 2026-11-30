-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevE.chi_pow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:20.494034+00:00
-- url     : https://prove2.me/submissions/beea6654-82dd-4f46-9333-e073f0e03889

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}
namespace Formalism.MainNotions.UnusedSlot80.LevE
theorem _root_.solution (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O)
    (hTc : IsCrys PD T.ρ) (c : ZMod n) (k : ℤ) (hk : 0 < k) :
    (algebraMap O LL (W.χΓ W.gam : O)) ^ k ≠ 1 := by
  intro h1
  have hv := (hH hCA T hTc c).2.1 k.toNat (by omega)
  have e1 : algebraMap O LL (Formalism.MainNotions.LiftingTheory.u₁ W ^ k.toNat - 1) = 0 := by
    rw [map_sub, map_one, map_pow, Formalism.MainNotions.LiftingTheory.u₁, map_pow]
    have : (algebraMap O LL (W.χΓ W.gam : O)) ^ (k.toNat : ℤ) = 1 := by
      rwa [show ((k.toNat : ℕ) : ℤ) = k by omega]
    rw [zpow_natCast] at this
    show ((algebraMap O LL ((W.χΓ W.gam : Oˣ) : O)) ^ (PD.p - 1)) ^ k.toNat - 1 = 0
    rw [← pow_mul, mul_comm, pow_mul, this, one_pow, sub_self]
  rw [e1, AddValuation.map_zero] at hv
  exact WithTop.top_ne_coe hv
end Formalism.MainNotions.UnusedSlot80.LevE
