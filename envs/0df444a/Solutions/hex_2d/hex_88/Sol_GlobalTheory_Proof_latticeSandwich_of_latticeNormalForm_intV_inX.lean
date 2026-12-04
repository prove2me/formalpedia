-- Prove2me | solution 1 for GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.intV_inX
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T13:13:59.900282+00:00
-- url     : https://prove2.me/submissions/5fbb0b97-88b2-4a4f-919d-83042d6891a6

import Theorems.hex_9e.hex_45.Thm_Formalism_L2_Col_ChainCounts_intAt_zero
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {n c : ℕ} {z : Fin n → E} (hz : IntV P z) : IntV P (Loc.inX E n c z) := by
  intro l
  simp only [Loc.inX, LinearMap.pi_apply, LinearMap.proj_apply]
  by_cases hl : l.1 < n
  · rw [dif_pos hl]
    exact hz ⟨l.1, hl⟩
  · rw [dif_neg hl]
    exact Formalism.L2.Col.ChainCounts.intAt_zero P
