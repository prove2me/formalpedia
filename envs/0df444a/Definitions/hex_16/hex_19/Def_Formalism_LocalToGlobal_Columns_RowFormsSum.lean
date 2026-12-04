-- Prove2me | Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_Columns_RowFormsSum
-- name    : Formalism_LocalToGlobal_Columns_RowFormsSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:33:15.882481+00:00
-- url     : https://prove2.me/theorems/1619f085-66fa-5647-8775-31f460b80014
-- title:
--   Row Forms Sum
-- statement:
--   Definitions and structural lemmas for Row Forms Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsSum.lean

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section Abstract
variable {Γ D M : Type} [Group Γ] [MulAction Γ D] [AddCommGroup M] [Module ℚ M]
theorem rf_smul_one_coset (N : Subgroup Γ) (γ : Γ) : γ • ((1 : Γ) : Γ ⧸ N) = ((1 : Γ) : Γ ⧸ N) ↔ γ ∈ N := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
def rf_stabEquiv (N : Subgroup Γ) (r : D) :
    MulAction.stabilizer N r ≃ MulAction.stabilizer Γ ((r, ((1 : Γ) : Γ ⧸ N)) : D × Γ ⧸ N) where
  toFun n := ⟨(n.1 : Γ), Prod.ext n.2 ((rf_smul_one_coset N _).mpr n.1.2)⟩
  invFun γ := ⟨⟨γ.1, (rf_smul_one_coset N _).mp (congrArg Prod.snd γ.2)⟩, congrArg Prod.fst γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Abstract
section TwoLevels
variable {X : Fields} {n r : ℕ} {ST SG SG0 : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) {ι : GLG X.E r SG0 →* GLG X.E n SG} {ΛP ΛK : LevFam X.E X.K n SG}
  {Λ0 : LevFam X.E X.K r SG0}
def rf_subN (ΛP ΛK : LevFam X.E X.K n SG) : Subgroup (FormG ΛP) where
  carrier := {g | (g.2.1 : GLG X.E n SG) ∈ ΛK.grp}
  one_mem' := ΛK.grp.one_mem
  mul_mem' := fun ha hb => ΛK.grp.mul_mem ha hb
  inv_mem' := fun ha => ΛK.grp.inv_mem ha
def rf_cosetEquiv (H : LevFam.Split ι ΛP ΛK Λ0) (hinj : ∀ a : ↥Λ0.grp, ι a.1 ∈ ΛK.grp → a = 1) :
    ↥Λ0.grp ≃ FormG ΛP ⧸ rf_subN ΛP ΛK :=
  Equiv.ofBijective (fun a => ((((1 : UF X.E n), (⟨ι a.1, (H.emb a).1⟩ : ↥ΛP.grp)) : FormG ΛP) : FormG ΛP ⧸ rf_subN ΛP ΛK)) (by
    constructor
    · intro a b hab
      have h1 := QuotientGroup.eq.mp hab
      have h2 : (ι a.1)⁻¹ * ι b.1 ∈ ΛK.grp := h1
      have h3 : ι ((a⁻¹ * b : ↥Λ0.grp) : GLG X.E r SG0) ∈ ΛK.grp := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
        exact h2
      exact (inv_mul_eq_one.mp (hinj _ h3))
    · intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
      obtain ⟨a, k, e1, -⟩ := H.fac g.2
      refine ⟨a, QuotientGroup.eq.mpr ?_⟩
      show (ι a.1)⁻¹ * g.2.1 ∈ ΛK.grp
      rw [e1, inv_mul_cancel_left]
      exact k.2)
end TwoLevels
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
end Rows
end Formalism.L2.Col


