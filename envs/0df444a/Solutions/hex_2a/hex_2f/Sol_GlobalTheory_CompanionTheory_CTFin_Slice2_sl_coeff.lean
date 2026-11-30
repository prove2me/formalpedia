-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.sl_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:03.84037+00:00
-- url     : https://prove2.me/submissions/182f73a1-e79d-4cbc-bb50-5618fcd49f6b

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_1c.hex_7b.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_toUnits_levK
import Theorems.hex_ed.hex_f8.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_coeff_comp
import Theorems.hex_9c.hex_45.Thm_GlobalTheory_CompanionTheory_CTFin_Slice2_sl_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E (r + s)) W) (F : Sm E (r + s))
    (a4 : ∀ g : GA E (r + s), (fun k : Kinf E (r + s) => (cptRep E (r + s) k F).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ)
    (m₁ : GA E r) (t : GL (Fin (r + s)) (Af E)) (κ : Kinf E (r + s)) (g : GA E s) :
    (fun k : Kinf E s => (cptRep E s k (sl F m₁ t κ)).1 g) ∈ GlobalTheory.Published.AutFin.coeffSpan (ρ.comp (levK E r s)) := by
  convert coeff_comp ρ κ (a4 (lev (Ad E) r s (m₁, g) * finGL E (r + s) t)) using 1
  funext k
  change (sl F m₁ t κ).1 (g * infGL E s (Unitary.toUnits k)) =
    F.1 (lev (Ad E) r s (m₁, g) * finGL E (r + s) t * infGL E (r + s) (Unitary.toUnits (levK E r s k * κ)))
  have e : Unitary.toUnits (levK E r s k * κ) = lev (Cinf E) r s (1, Unitary.toUnits k) * Unitary.toUnits κ := by
    rw [map_mul, toUnits_levK]
  rw [sl_inf, e]
end GlobalTheory.CompanionTheory.CTFin.Slice2
