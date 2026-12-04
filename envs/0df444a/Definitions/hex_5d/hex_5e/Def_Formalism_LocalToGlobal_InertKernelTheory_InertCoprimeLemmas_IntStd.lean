-- Prove2me | Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:34.80464+00:00
-- url     : https://prove2.me/theorems/5d5e5c92-14d3-5a14-89fe-43c221013eac
-- title:
--   Int Std
-- statement:
--   Definitions and structural lemmas for Int Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntStd.lean

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
section Coef
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
def Good (c : ℂ) : Prop := c ∈ Qbar ∧ IsIntP (lamC lam c)
variable {D : D7} {N N' : ℕ}
end Coef
section Rep
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
def Rep (Pt : VC D N N' → Prop) (F G : VC D N N' → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → VC D N N'), (∀ k, Good lam (c k)) ∧ (∀ k, Pt (s k)) ∧
    F = fun z => ∑ k, c k * U D T (s k) G z
variable {lam T}
end Rep
section Lat
variable {p : ℕ} {D : D7} {N N' : ℕ}
end Lat
end Formalism.L2.KerInert.ISd
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity ISd
end Formalism.L2.KerInert


