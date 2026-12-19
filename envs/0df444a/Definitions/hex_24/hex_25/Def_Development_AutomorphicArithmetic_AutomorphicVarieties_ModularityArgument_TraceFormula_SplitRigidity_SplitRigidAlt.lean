-- Prove2me | Definitions.hex_24.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_SplitRigidAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_SplitRigidity_SplitRigidAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:56:06.143413+00:00
-- url     : https://prove2.me/theorems/24255266-cf75-5d8e-91ae-8ca707649b0a
-- title:
--   Split Rigid Alt
-- statement:
--   Definitions and structural lemmas for Split Rigid Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/SplitRigidity/SplitRigidAlt.lean

import Definitions.hex_ff.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_SecondFromFirstStatement
import Definitions.hex_ec.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GaloisFromTraceFormula_EvaluationAtUnitaryOne
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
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
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.RgJS Formalism.L2.Host
namespace UpperTheory.V.Z.Tf.SR
def SplitRigid : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CG E n, π.IsUnitary →
  ∀ (J : Type) [Fintype J] (a : J → ℕ) (P : ∀ j, CG E (a j)), (∀ j, 1 ≤ a j) → (∀ j, (P j).IsUnitary) →
    (∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w →
      ∃ b : J → Multiset ℂˣ, (∀ j, (P j).HasSat w (b j)) ∧ π.HasSat w (∑ j, b j)) →
    ∃ j, (⟨a j, P j⟩ : Σ m, CG E m) = ⟨n, π⟩
def ShareBd : Prop := ForSys fun q X _ A => ∀ (x : X) (I : Set _) (M : ℕ) (z : Fin M → X) (c : _ → ℂ), 1 ≤ M → Function.Injective z →
  (∀ w, ‖c w‖ = 1) → (∀ w ∈ I, c w = 1) → (∀ (i : Fin M) w (k : ℕ), ∑ b, A (z i) w b ^ k = c w ^ (i.val * k) * ∑ a, A x w a ^ k) →
  ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (∑' p : {p : _ × ℕ // p.1 ∈ I}, lterm q (A x) (A x) σ p.1).re ≤ -Real.log (σ - 1) / M + C
def AbsShare : Prop := ForSys fun q X _ A => ∀ (x : X) (I : Set _) (J : Type) [Fintype J] (y : J → X) (M : ℕ) (C : ℝ),
  16 * (Fintype.card J + 1) ^ 2 ≤ M →
  (∀ σ : ℝ, 1 < σ → σ ≤ 2 → (∑' p : {p : _ × ℕ // p.1 ∈ I}, lterm q (A x) (A x) σ p.1).re ≤ -Real.log (σ - 1) / M + C) →
  (∀ w ∉ I, ∀ k : ℕ, ∑ a, A x w a ^ k = ∑ j, ∑ b, A (y j) w b ^ k) → ∃ j, y j = x
def AntiTw : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∃ χ : HChar E,
  (∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, χ.UnrAt w ∧ ‖((χ.val w : ℂˣ) : ℂ)‖ = 1 ∧ (¬ IsSplitAt w → χ.val w = 1)) ∧
  ∀ (n : ℕ) (π : CG E n), 1 ≤ n → π.IsUnitary →
    (∀ i : ℕ, (π.twist (χ ^ i)).IsUnitary) ∧ Function.Injective fun i : ℕ => π.twist (χ ^ i)
end UpperTheory.V.Z.Tf.SR
end


