-- Prove2me | Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:10:12.562798+00:00
-- url     : https://prove2.me/theorems/84eab16b-b087-5cb8-b3ba-c63f9f994331
-- title:
--   All Rows Et One
-- statement:
--   Definitions and structural lemmas for All Rows Et One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtOne.lean

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
namespace Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
instance instFactG (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
abbrev eJv (kv : Σ k : Fin 2, D.nd.PlG k) (ψ : AddChar (ZMod (D.host.g kv.1)) ℂ) :
    MonoidAlgebra ℂ (GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :=
  eJ (D.host.g kv.1) D.R.r D.R.k (D.R.m / 2 - 1) ψ
variable (hS : Function.Surjective (rhoX X))
section Val
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
def Nc (k : Fin 2) (f : Polynomial (ZMod (D.host.g k))) : ℂ := (eJk D k (ψ₀ k) * D.ntypes.eSer k f).coeff 1
def Zc (k : Fin 2) : ℂ := (eJk D k (ψ₀ k)).coeff 1
end Val
section Fact
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
end Fact
section Cyl
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
end Cyl
section Final
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
end Final
section Main
end Main
end Formalism.L2.SG.Pf.AllRowsEtOne


