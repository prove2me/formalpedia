-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rowTieSelf_main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:23:18.677808+00:00
-- url     : https://prove2.me/submissions/c20487a3-879a-4d4e-8e59-ff29257ab398

import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_1a.hex_e2.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqSelfOfUnitGerm
import Definitions.hex_32.hex_e9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfCuts
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_5b.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLogConstantCoeff
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Definitions.hex_e4.hex_4f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAxesSelfSt
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_fc.hex_a4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMain
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_CharacterGerms_CoefficientIdentitySelfConjugate
import Definitions.hex_df.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieVals
import Definitions.hex_af.hex_4b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfU
import Definitions.hex_41.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjHolds
import Definitions.hex_53.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMainS
import Theorems.hex_8c.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_RF_value_blocks_self_conj_finite
import Theorems.hex_2b.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_descent_holds
import Theorems.hex_84.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_germLiftSelf_holds
import Theorems.hex_c2.hex_3d.Thm_Formalism_L2_FormalSeriesBounds_hypsSelf_main
import Theorems.hex_22.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_labSGeo_of_core
import Theorems.hex_5a.hex_07.Thm_Formalism_L2_FormalSeriesBounds_unitSelf_holds
import Theorems.hex_f9.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_self_of_unit_germ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField Formalism.L2.FormalSeriesBounds.RF
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
variable {Xo c}
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} [Fintype Orb]
theorem solution (G : GeoInS Xo c) (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    {C3 : IntChart T io y} {ι : T.Fr →+* C} (hι : EmbOK T V ι)
    (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E)))) {k : ℕ}
    {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ι k Y) {lab : LabS E C Orb 2}
    (ha : LabSArith V io ι lab) (hr : lab.RankOK Dw) :
    ∃ X : ∀ o, RowData C V 2 (fun _ => lab.II Dw o) (JJ fun _ => lab.II Dw o),
      (∀ o, (X o).n = lab.n ∧ (X o).m = lab.j + lab.j' ∧ (X o).rh = 0 ∧ (∀ g b, (X o).big g b ↔ lab.big o g b) ∧
        ∀ (g : Fin 2) (x : lab.II Dw o), ((X o).G g).ty (Sum.inl x) = if g = 0 then x.1 else x.1 + lab.hd) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a n →
        ∀ (N : ℕ) (pl : Fin N × Fin 2 ↪ Fin n) (F : ∀ o, Flag (X o)) (nW : ℕ), nW ≤ 2 * N + 1 →
        ∀ gaC : Orb → ZMod 2 → ℕ → ℕ,
        (∀ o g t (q : Fin ((X o).rkF g t)), ((F o).en g t q).2.val = q.val) →
        (∀ o, (X o).Alt) → lab.j' < lab.n → (∀ o s q, gaC o s q ≠ 0 → 1 ≤ q ∧ q ≤ (X o).rkF 0 s) →
        WtTieC Dw.mult lab.tau gaC (fun τ i => a (τ, i)) →
        ValBlocksC X F nW gaC ν := by
  refine ⟨fun o => rdS Y (selfOfLab ha (labSGeo_of_core Xo c G.lab hstar T io y C3 C V ι hι k Y hY Orb 2 lab ha))
    (hypsSelf_main G hstar hι hd hY ha hr) o, fun o => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩, ?_⟩
  intro a n ν hν N pl F nW hn gaC std hA hj supp tie
  exact value_blocks_self_conj_finite (descent_holds Xo c) hι hY ha _ (hypsSelf_main G hstar hι hd hY ha hr) a n
    (valuation_eq_self_of_unit_germ Y _ _ _ n (unitSelf_holds Y _) (germLiftSelf_holds Y _ _)) ν hν pl F nW hn gaC std hA hj
    supp tie
