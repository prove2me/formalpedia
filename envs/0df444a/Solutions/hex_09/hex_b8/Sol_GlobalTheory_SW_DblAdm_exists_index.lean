-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.exists_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:14.816169+00:00
-- url     : https://prove2.me/submissions/bfdc8c38-dda4-4e66-820a-8b4505330c3a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_SW_DblAdm_red_rows
import Theorems.hex_51.hex_01.Thm_GlobalTheory_SW_DblAdm_exists_rep
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
variable [IsCMField E]
variable {g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution {D : Level X} {hn : r ≤ n} [Fintype D.J]
    {s : Finset (Matrix (Fin n) (Fin r) E)} (hc : s.card = Nat.card D.J)
    (h1 : ∀ y ∈ s, ‖D.dat hn y‖ = 1)
    (h2 : ∀ y ∈ s, ∀ y' ∈ s, (∀ k, Cong X D.𝔪 (y k) (y' k)) → y = y') :
    ∃ e : D.J ≃ s, ∀ k, Rep D hn k (e k) ∧ D.dat hn (e k) = (D.lam k : ℂˣ) := by
  choose f hf using fun y : s => exists_rep (h1 y y.2)
  have hi : Function.Injective f := fun y y' e => Subtype.ext <| h2 _ y.2 _ y'.2 <|
    (red_rows E r X n D hn (f y) y (hf y).1).1 y' (e ▸ (hf y').1)
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hi, by rw [Fintype.card_coe, hc, Nat.card_eq_fintype_card]⟩
  refine ⟨(Equiv.ofBijective f hb).symm, fun k => ?_⟩
  have := hf ((Equiv.ofBijective f hb).symm k)
  rwa [show f ((Equiv.ofBijective f hb).symm k) = k from
    (Equiv.ofBijective f hb).apply_symm_apply k] at this
end GlobalTheory.SW.DblAdm
