-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.radMax_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:15:17.623973+00:00
-- url     : https://prove2.me/submissions/0e61e893-c664-4286-8fa4-b9ff7e38c1cf

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_2c.hex_88.Thm_PositivityTheory_RL_even_im_hermitian_sub
import Theorems.hex_43.hex_08.Thm_PositivityTheory_ThKF_PC_exists_fock
import Theorems.hex_9d.hex_6a.Thm_PositivityTheory_ThKF_Unit_hasExp_div
import Theorems.hex_ce.hex_28.Thm_PositivityTheory_ThKF_Unit_one_data
import Theorems.hex_1a.hex_bd.Thm_PositivityTheory_ThKF_Unit_radMax_pair
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hF : FockEx) (hP : PolRange) (h1 : LieFirst) (h2 : LieSecond) : RadMax := by
  intro F E _ _ _ _ _ σ B a a' G X om om' t
  have par := PositivityTheory.RL.even_im_hermitian_sub F E σ B a a' G X om om' t
  have hg := t.geo
  have hb := t.base
  have hc := t.chars
  have od : ∀ w, One (a - G.p) G.p (a + a' - (G.p + G.q)) (G.p + G.q) (-(((B.mβ w - B.mα w : ℤ) : ℂ) / 2)) ∧
      One G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) (-(((B.mα w - B.mβ w : ℤ) : ℂ) / 2)) := fun w => by
    have k := hg.kappa w
    obtain ⟨m, hm⟩ := par w
    obtain ⟨m', hm'⟩ := hg.even
    have e1 := hg.lt
    have e2 := hg.eBig
    have e3 := hg.aBig
    have ek : (((B.mα w - B.mβ w).toNat : ℕ) : ℤ) = B.mα w - B.mβ w := Int.toNat_of_nonneg (by omega)
    have := one_data ⟨a, a', G.p, G.q, (B.mα w - B.mβ w).toNat⟩ (by constructor <;> simp only <;> omega)
    have ec : (((B.mα w - B.mβ w).toNat : ℕ) : ℂ) = ((B.mα w - B.mβ w : ℤ) : ℂ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) ek
    simp only [ec] at this
    refine ⟨?_, this.2⟩
    rw [show -(((B.mβ w - B.mα w : ℤ) : ℂ) / 2) = ((B.mα w - B.mβ w : ℤ) : ℂ) / 2 by push_cast; ring]
    exact this.1
  obtain ⟨A, C, Φ, fr, a1, a2, hΦ⟩ := PC.exists_fock hF (PositivityTheory.ThKG.pairV t)
  obtain ⟨A', C', Φ', fr', a1', a2', hΦ'⟩ := PC.exists_fock hF (PositivityTheory.ThKG.pairV' t)
  have hwp : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V.J) (incM F G.W.J) G.M.co X.β (X.β / X.α) om := t.weil
  have hwp' : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V'.J) (incM F G.W.J) G.M'.co X.α (X.α / X.β) om' := t.weil'
  obtain ⟨d, hd, hB1⟩ := hwp.2.1
  obtain ⟨d', hd', hB1'⟩ := hwp'.2.1
  exact ⟨radMax_pair hb.cm fr hΦ.1 (hP F E σ _ _ _ _ _ _ G.V G.W G.M B.ψ B.emb A C Φ hb.cm hb.std fr a1 a2 hΦ)
      (h1 F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co d 1 Complex.I A C Φ _ _ _ hb.cm hb.std fr hΦ hd hB1
        (hasExp_div B.emb hc.expβ hc.expα))
      (h2 F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M.co 1 Complex.I A C Φ _ X.β B.mβ hb.cm hb.std fr hΦ hwp.1 hc.expβ)
      (fun w => by simp [map_ofNat]) fun w => (od w).1,
    radMax_pair hb.cm fr' hΦ'.1 (hP F E σ _ _ _ _ _ _ G.V' G.W G.M' B.ψ B.emb A' C' Φ' hb.cm hb.std fr' a1' a2' hΦ')
      (h1 F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co d' 1 Complex.I A' C' Φ' _ _ _ hb.cm hb.std fr' hΦ' hd' hB1'
        (hasExp_div B.emb hc.expα hc.expβ))
      (h2 F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ G.M'.co 1 Complex.I A' C' Φ' _ X.α B.mα hb.cm hb.std fr' hΦ' hwp'.1 hc.expα)
      (fun w => by simp [map_ofNat]) fun w => (od w).2⟩
