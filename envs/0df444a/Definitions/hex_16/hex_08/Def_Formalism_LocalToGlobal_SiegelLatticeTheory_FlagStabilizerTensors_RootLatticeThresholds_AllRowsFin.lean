-- Prove2me | Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:40:28.353742+00:00
-- url     : https://prove2.me/theorems/160871e6-8dc1-5cde-bfb0-ef629d826b17
-- title:
--   All Rows Fin
-- statement:
--   Definitions and structural lemmas for All Rows Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsFin.lean

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_c3.hex_6e.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_eq_one_iff
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
namespace Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
def V : ℝ := (X.B.μf (X.B.I.Kg X.B.g)).toReal
def BiInv (f : X.B.I.Gf → ℂ) : Prop :=
  (∀ x, f x ≠ 0 → x ∈ X.B.I.Kset) ∧ (∀ x, ∀ n ∈ X.B.I.Kg X.B.g, f (x * n) = f x) ∧
    (∀ x, ∀ n ∈ X.B.I.Kg X.B.g, f (n * x) = f x)
instance instNeZeroG (D : D7) (k : Fin 2) : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
instance finiteReductionGroup (D : D7) : Fintype (G0g D.nd) := by classical infer_instance
variable {X} (hS : Function.Surjective (rhoX X))
include hS
def sec (γ : G0g D.nd) : KSub X.B.I := Classical.choose (hS γ)
def hat (f : X.B.I.Gf → ℂ) (γ : G0g D.nd) : ℂ := (V X : ℂ) * f (sec hS γ)
theorem ker_eq : (rhoX X).ker = KgN X.B.I X.B.g := by
  ext x
  rw [MonoidHom.mem_ker, rhoX_eq_one_iff]
  rfl
def qEquiv : (KSub X.B.I ⧸ KgN X.B.I X.B.g) ≃* G0g D.nd :=
  (QuotientGroup.quotientMulEquivOfEq (ker_eq hS).symm).trans (QuotientGroup.quotientKerEquivOfSurjective _ hS)
def instFintypeQ : Fintype (KSub X.B.I ⧸ KgN X.B.I X.B.g) := Fintype.ofEquiv _ (qEquiv hS).symm.toEquiv
end Formalism.L2.SG.Pf.AllRowsFin


