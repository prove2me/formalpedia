-- Prove2me | Definitions.hex_78.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_Adelise
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_Adelise
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:12:41.444117+00:00
-- url     : https://prove2.me/theorems/78085219-16ad-5d3e-bad8-e3b714fe82f6
-- title:
--   Adelise
-- statement:
--   Definitions and structural lemmas for Adelise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/Adelise.lean

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
namespace UpperTheory.V.Sd
def Adelise : Prop :=
  ∀ (k N : ℕ) [NeZero N], 2 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (g : Eigenform k N χ), ∃ (ω : HChar ℚ) (φ : TR.Sm ℚ 2),
    IsOfFinOrder ω ∧ (∀ w : Pl ℚ, ¬ normV w ∣ N → ω.UnrAt w ∧ ((ω.val w : ℂˣ) : ℂ) = χ (normV w : ZMod N)) ∧
    IsEigHol k (fun w => N.factorization (normV w)) ω φ (fun w => g.a (normV w)) ∧ TR.IsCuspForm φ
def PStab : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) (w.adicCompletion F)) V) (x : V) (a b : ℂ), x ≠ 0 → x ∈ Hi.fixd ρ (K1 w 0) →
    Uop w ρ 0 x = (a + b) • x → (normV w : ℂ) • ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) (atFin w (unif w))) x = (a * b) • x →
    b ≠ (normV w : ℂ) * a → HasU w ρ 1 a
end UpperTheory.V.Sd


