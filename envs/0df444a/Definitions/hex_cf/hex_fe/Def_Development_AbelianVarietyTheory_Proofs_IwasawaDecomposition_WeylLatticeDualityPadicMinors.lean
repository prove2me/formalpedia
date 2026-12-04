-- Prove2me | Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualityPadicMinors
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:15:56.97056+00:00
-- url     : https://prove2.me/theorems/cffe9bdb-bf4d-596d-9998-11c15fb53260
-- title:
--   Weyl Lattice Duality Padic Minors
-- statement:
--   Definitions and structural lemmas for Weyl Lattice Duality Padic Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylLatticeDualityPadicMinors.lean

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
namespace GlobalTheory.WeylLatDualPf
def rho (p : ℕ) [Fact p.Prime] {Lt : Type} (N : ℕ) (s : Lt) :
    MvPolynomial (Fin N × Fin N) ℤ →+* MvPolynomial (Lt × ℕ × Fin N) ℂ_[p] :=
  (rename (fun v : Fin N × Fin N => (s, (v.2 : ℕ), v.1))).toRingHom.comp (map (Int.castRingHom ℂ_[p]))
end GlobalTheory.WeylLatDualPf


