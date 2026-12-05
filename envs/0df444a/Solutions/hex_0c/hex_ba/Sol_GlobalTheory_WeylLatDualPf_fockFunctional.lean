-- Prove2me | solution 1 for GlobalTheory.WeylLatDualPf.fockFunctional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:12:17.101708+00:00
-- url     : https://prove2.me/submissions/8e44a6da-23d0-48a0-872f-4e61e12bb02e

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_f7.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramInjectivity_InstFintypeColChoice
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_c4.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwInjective
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_79.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingDualWeylStatement
import Definitions.hex_29.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnProductTransitionMatricesStatement
import Definitions.hex_1b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeIntegralColumnMinorExpansionStatement
import Definitions.hex_c2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFockFunctionalOnNablaXProductsStatement
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
import Theorems.hex_8e.hex_5d.Thm_GlobalTheory_T_exists_fock_functional_on_nablaX_products
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
attribute [local instance 2000] RelEmbedding.instFintype
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualPf
theorem solution (p : ℕ) [Fact p.Prime] {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N : ℕ) (nu : Lt → YoungDiagram)
    (hY : ∀ s, (nu s).colLen 0 ≤ N) (g : Lt → MvPolynomial (Fin N × Fin N) ℤ) :
    ∃ Ψ : Module.Dual ℂ_[p] (MvPolynomial (Lt × ℕ × Fin N) ℂ_[p]),
      ∀ J : (∀ s, ∀ c : Fin ((nu s).rowLen 0), Fin ((nu s).colLen c) ↪o Fin N),
        Ψ (map (Int.castRingHom ℂ_[p]) (WeylLatticeDuality.nablaX N nu J)) =
          ∏ s, ((Formalism.GradedWeylDivisibility.fockQ (map (Int.castRingHom ℚ) (g s))
            (map (Int.castRingHom ℚ) (GlobalTheory.WeylMinorDual.colProd ℤ N (nu s) (hY s) (J s))) : ℚ) : ℂ_[p]) := by
  exact GlobalTheory.T.exists_fock_functional_on_nablaX_products p N nu hY g
