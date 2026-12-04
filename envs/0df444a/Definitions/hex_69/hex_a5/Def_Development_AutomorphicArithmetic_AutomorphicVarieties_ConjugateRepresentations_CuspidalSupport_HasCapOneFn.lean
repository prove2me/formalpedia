-- Prove2me | Definitions.hex_69.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:46:23.379486+00:00
-- url     : https://prove2.me/theorems/69a538f6-8dfd-5bdb-b521-85c24ddb6389
-- title:
--   Has Cap One Fn
-- statement:
--   Definitions and structural lemmas for Has Cap One Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CuspidalSupport/HasCapOneFn.lean

import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun
namespace UpperTheory.V.Cj.S
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
abbrev locOf {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin a) (Af E)) V)
    (w : HeightOneSpectrum (𝓞 E)) : Representation ℂ (GL (Fin a) (w.adicCompletion E)) V :=
  ρ.comp (locGL E a w)
variable [IsTotallyComplex E]
def HasCap (φ : Sm E a) (m : (E →+* ℂ) → Multiset ℂ) : Prop :=
  ∀ t, Multiset.card (m t) = a ∧ ∀ u, cap t u φ = ((m t).map (u + ·)).prod • φ
def CuspSupport : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    ∀ (τ : SmIrr (GL (Fin a) (Af E))) (m : (E →+* ℂ) → Multiset ℂ) (j : τ.V →ₗ[ℂ] Sm E a), j ≠ 0 →
      (∀ g v, j (τ.ρ g v) = finRep E a g (j v)) → (∀ v, IsAutForm (j v)) → (∀ v, HasCap (j v) m) →
      (∃ π : CuspSub E a, UpperTheory.V.Af.IsFinComp π τ ∧ ∀ t, π.HasInfChar t (m t)) ∨
        ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (π : ∀ i, CG E (n i)) (μ : ι → (E →+* ℂ) → Multiset ℂ),
          2 ≤ Fintype.card ι ∧ (∀ i, 1 ≤ n i) ∧ (∀ i, n i < a) ∧ ∑ i, n i = a ∧
          (∀ i t, (π i).HasInfChar t (μ i t)) ∧ (∀ t, ∑ i, μ i t = m t) ∧
          ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B : ι → Multiset ℂˣ,
            (∀ i, (π i).HasSat w (B i)) ∧ HasSatGL w (locOf τ.ρ w) (∑ i, B i)
end UpperTheory.V.Cj.S


