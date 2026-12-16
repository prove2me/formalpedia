-- Prove2me | Definitions.hex_c0.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_AuxiliaryInertOddPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:38:49.433711+00:00
-- url     : https://prove2.me/theorems/c0d90d23-ade8-5ceb-a690-4a40a6b61fb9
-- title:
--   Auxiliary Inert Odd Prime
-- statement:
--   Definitions and structural lemmas for Auxiliary Inert Odd Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/AuxiliaryInertOddPrime.lean

import Mathlib
import Definitions.hex_7b.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PadicUnitNorm
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_2f.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IntegOfMem
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_2e.hex_9a.Thm_GlobalTheory_AboveL_Near_refl
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Mum_SamePol_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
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
open NumberField IsDedekindDomain Matrix GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.CongL
open UpperTheory.Gal.W2.Seed UpperTheory.Gal.Int.Geo
namespace UpperTheory.Gal.G1
def AuxiliaryInertOddPrime : Prop := ∀ d : ℕ, 0 < d → ∀ b : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), b < p ∧ IsSquare (-(d : ℚ_[p]))
def ArithK : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (d : ℕ), 0 < d → ∀ x : E, x ^ 2 = -(d : E) →
  ∀ (τ₀ : E →+* ℂ) (Q : Finset ℕ), (∀ q ∈ Q, ∃ _ : Fact q.Prime, IsSquare (-(d : ℚ_[q]))) →
  ∃ A : Arith E, A.τ₀ = τ₀ ∧ (∃ f : ℚ, f ≠ 0 ∧ 2 * (A.ω : E) - (A.tr : E) = (f : E) * x) ∧
    (∀ (q : ℕ) [Fact q.Prime], IsSquare (-(d : ℚ_[q])) → A.SplitK q) ∧ ∀ q ∈ Q, A.Good q
def ScOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Even (Module.finrank ℚ (maximalRealSubfield E)) →
  ∀ (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p), Odd n → Sc S.D S.G
def DatumEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (a : ℕ), Odd a → ∀ d : ℕ,
  FieldOK E l d → ∀ x : E, x ^ 2 = -(d : E) → ∀ (τ₀ : E →+* ℂ) (Q : Finset ℕ), (∀ q ∈ Q, ∃ _ : Fact q.Prime, SqAt d q) → ∀ b : ℕ,
  ∃ (A : Arith E) (p : ℕ) (_ : Fact p.Prime) (S : Setup A a p), b < p ∧ p ∉ Q ∧ SqAt d p ∧ A.τ₀ = τ₀ ∧ Sc S.D S.G ∧
    (∃ f : ℚ, f ≠ 0 ∧ 2 * (A.ω : E) - (A.tr : E) = (f : E) * x) ∧
    (∀ (q : ℕ) [Fact q.Prime], SqAt d q → A.SplitK q) ∧ (∀ q ∈ Q, A.Good q) ∧
    ∃ e : ℕ, 0 < e ∧ ∀ (q : ℕ) [Fact q.Prime], SqAt d q → ¬ q ∣ e → A.Good q
def RootAt : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (q : ℕ), q.Prime → A.SplitK q →
  ∀ w : HeightOneSpectrum (𝓞 E), (q : 𝓞 E) ∈ w.asIdeal →
  ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 - A.tr * r + A.nm ∧ A.ω - (r : 𝓞 E) ∈ w.asIdeal
def AtPrimeEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p)
  (x : E) (f : ℚ), 2 * (A.ω : E) - (A.tr : E) = (f : E) * x → ∀ q : ℕ, q.Prime → q ≠ p → A.Good q →
  ∀ w : HeightOneSpectrum (𝓞 E), (q : 𝓞 E) ∈ w.asIdeal →
  ∃ r : ℤ, ∀ w' : HeightOneSpectrum (𝓞 E), OneK x w w' →
    A.ω - (r : 𝓞 E) ∈ w'.asIdeal ∧ AtPrime S.D q r w'.asIdeal ∧ IsPl (D := S.D) (RingEquiv.refl E) w' w'.asIdeal
def StdForm : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (A : Arith E) (n p : ℕ) [Fact p.Prime] (S : Setup A n p),
  ∃ β : S.G.Cˣ, mat S β = Matrix.diagonal (fun i => ((A.dg n i : 𝓞 E) : E)) ∧ sh S.G β = β ∧
    ∀ v : InfinitePlace S.G.F, ∀ x : Fin S.G.n → ℂ, x ≠ 0 →
      (sigPosH (S.G.gram_herm v) = 1 → 0 < (star x ⬝ᵥ ((S.G.gram v * S.G.psi v ((β⁻¹ : S.G.Cˣ) : S.G.C)) *ᵥ x)).re) ∧
      (sigPosH (S.G.gram_herm v) ≠ 1 → (star x ⬝ᵥ ((S.G.gram v * S.G.psi v ((β⁻¹ : S.G.Cˣ) : S.G.C)) *ᵥ x)).re < 0)
end UpperTheory.Gal.G1


