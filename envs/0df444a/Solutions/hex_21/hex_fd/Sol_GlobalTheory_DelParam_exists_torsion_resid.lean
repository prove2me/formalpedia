-- Prove2me | solution 1 for GlobalTheory.DelParam.exists_torsion_resid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:16:03.048583+00:00
-- url     : https://prove2.me/submissions/a2cd05fb-decb-495c-8465-fba910254df8

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_PadicUnitGen_exists_lift
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_TorsionCard_exists_lift
import Theorems.hex_e9.hex_d4.Thm_GlobalTheory_WachTie_mem_DelF_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ} [Fact l.Prime]
variable (χ : W.Gam →* ℤ_[l]ˣ)
namespace GlobalTheory.DelParam
theorem _root_.solution (hl : l ≠ 2) (hχ : Function.Injective χ)
    (hk : ∀ x, red l x = 1 → ∃ g, χ g = x) (g : W.Gam) :
    ∃ d ∈ W.DelF, resid W χ d = resid W χ g := by
  obtain ⟨x, hx, hxu⟩ := exists_lift hl (red l (χ g))
  obtain ⟨h, hh⟩ := hk (x * (χ g)⁻¹) (by rw [map_mul, map_inv, hxu, mul_inv_cancel])
  have e : χ (h * g) = x := by rw [map_mul, hh, inv_mul_cancel_right]
  exact ⟨h * g, (mem_DelF_iff W _).2 (hχ.isOfFinOrder_iff.1 (e ▸ hx)), by rw [resid, e, hxu, resid]⟩
end GlobalTheory.DelParam
