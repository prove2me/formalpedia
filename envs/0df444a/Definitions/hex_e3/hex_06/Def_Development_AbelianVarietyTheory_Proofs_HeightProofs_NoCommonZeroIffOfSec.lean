-- Prove2me | Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:29:39.315783+00:00
-- url     : https://prove2.me/theorems/e3064d1a-3398-5445-bf11-5376eab1de23
-- title:
--   No Common Zero Iff Of Sec
-- statement:
--   Definitions and structural lemmas for No Common Zero Iff Of Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NoCommonZeroIffOfSec.lean

import Mathlib
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OrderValuation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_ordVal_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TransferCompare
open Formalism.L2.Pj NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.PjFree (valSet algCls cusp Unf regular₂ trivSet isVal_valSet DomWt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36 (algVal allVal ordVal Comb LeastLe Transfer TransferAt TransferInt TransferComb TransferLeast
  ordVal_smul)
section Order
end Order
section Approx
variable {K : Type} [Field K] [NumberField K]
end Approx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Objects
variable (Xo c)
variable {Xo c}
end Objects
section Joint
variable (Xo c) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def JointInt : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ F ∈ cusp Xo c U a n,
    (∀ la, ∀ v ∈ algVal Xo c la, 0 ≤ v F) → (∀ la, ∀ v ∈ allVal Xo c la, 0 ≤ v F) ∧ ∀ o ∈ ordVal Xo c, 0 ≤ o F
def JointComb (nz : ∀ {m : ℕ}, (Fin m → Rul Xo c) → Prop) : Prop :=
  ∀ (aL : (E →+* ℂ) × ℕ → ℕ) (nL : ℕ) (aE : (E →+* ℂ) × ℕ → ℕ) (nE : ℕ),
    Dom aL nL → Dom aE nE → ∀ (m : ℕ) (w : Fin m → Rul Xo c), (∀ k, w k ∈ cusp Xo c U aL nL) → nz w →
    ∀ η ∈ cusp Xo c U aE nE, ∀ (ν : HeightOneSpectrum (𝓞 c.F) → ℝ) (c' : ℝ), 0 ≤ c' →
      (∀ la, ∀ v ∈ algVal Xo c la, Comb w η (ν la) c' v) →
        (∀ la, ∀ v ∈ allVal Xo c la, Comb w η (ν la) c' v) ∧ ∀ o ∈ ordVal Xo c, Comb w η 0 c' o
def JointLeast (nz : ∀ {m : ℕ}, (Fin m → Rul Xo c) → Prop) : Prop :=
  ∀ (aL : (E →+* ℂ) × ℕ → ℕ) (nL : ℕ), Dom aL nL →
    ∀ (m : ℕ) (w : Fin m → Rul Xo c), (∀ k, w k ∈ cusp Xo c U aL nL) → nz w →
    ∀ ν : HeightOneSpectrum (𝓞 c.F) → ℝ,
      (∀ la, ∀ v ∈ algVal Xo c la, LeastLe w (ν la) v) → ∀ la, ∀ v ∈ allVal Xo c la, LeastLe w (ν la) v
def BoundedDenominators : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ F ∈ cusp Xo c U a n,
    ∃ b : c.F, b ≠ 0 ∧ ∀ la, ∀ v ∈ algVal Xo c la, 0 ≤ v (b • F)
def BoundsSpread : Prop :=
  ∀ (aL : (E →+* ℂ) × ℕ → ℕ) (nL : ℕ), Dom aL nL → ∀ (m : ℕ) (w : Fin m → Rul Xo c),
    (∀ k, w k ∈ cusp Xo c U aL nL) → GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36.NoCommonZero w →
    ∀ la la' : HeightOneSpectrum (𝓞 c.F),
      (∀ ν : ℝ, (∀ v ∈ algVal Xo c la, LeastLe w ν v) → ∃ ν' : ℝ, ∀ v ∈ algVal Xo c la', LeastLe w ν' v) ∧
      ∀ (aE : (E →+* ℂ) × ℕ → ℕ) (nE : ℕ), Dom aE nE → ∀ η ∈ cusp Xo c U aE nE, ∀ ν c' : ℝ, 0 ≤ c' →
        (∀ v ∈ algVal Xo c la, Comb w η ν c' v) → (∀ v ∈ algVal Xo c la', 0 ≤ v η) →
          ∃ ν' : ℝ, ∀ v ∈ algVal Xo c la', Comb w η ν' c' v
variable {Xo c U}
variable (Xo c)
variable (U)
end Joint
end GlobalTheory.TransferCompare


