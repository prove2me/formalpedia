-- Prove2me | Definitions.hex_d5.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoOfUseN
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_KatoTwoOfUseN
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:11.776146+00:00
-- url     : https://prove2.me/theorems/d51ab198-61df-50bd-ad48-e9b6dc99ea96
-- title:
--   Kato Two Of Use N
-- statement:
--   Definitions and structural lemmas for Kato Two Of Use N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/KatoTwoOfUseN.lean

import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_KatoNOfKato
import Definitions.hex_cb.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbs
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.Z.Kato
structure Used (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K]
    [Algebra K Ω] (e N : ℕ) (θ ψ : G ℚ Ω →* (Qbar l)ˣ) (W : G ℚ Ω →* GL (Fin 2) (Qbar l)) : Prop where
  l_odd : l ≠ 2
  e_pos : 1 ≤ e
  gen : ¬ l - 1 ∣ 2 * e
  quad : Module.finrank ℚ K = 2
  imag : IsTotallyComplex K
  l_cop : ¬ l ∣ (discr K).natAbs * classNumber K
  N_pos : 1 ≤ N
  N_even : Even N
  cop : (discr K).natAbs.Coprime N
  θ_ker : θ.ker = galOf ℚ K Ω
  θ_sq : ∀ g, θ g ^ 2 = 1
  ψ_mu : Af.KillsMu N ψ
  ψ_ord : ∃ m : ℕ, ¬ l ∣ m ∧ ∀ g, ψ g ^ m = 1
  ψ_ine : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∀ s ∈ Ine (F := ℚ) A, ψ s ^ 2 = 1
  even : ∃ cc : G ℚ Ω, (∃ φ : Ω →+* ℂ, ∀ x, φ (cc x) = starRingEnd ℂ (φ x)) ∧ cycBar ℚ Ω l cc ^ (e : ℤ) * ψ cc = 1
  level : Af.Level l (N * (discr K).natAbs) ![(e : ℤ), -(e : ℤ)] W
  ord : Lit.OrdPoly (e : ℤ) (-(e : ℤ)) W
  det : ∀ g, (W g : Matrix (Fin 2) (Fin 2) (Qbar l)).det = θ g
  tr_ine : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∀ s ∈ Ine (F := ℚ) A,
    (W s : Matrix (Fin 2) (Fin 2) (Qbar l)).trace =
      ((cycBar ℚ Ω l s ^ (e : ℤ) * ψ s : (Qbar l)ˣ) : Qbar l) + (((cycBar ℚ Ω l s ^ (e : ℤ) * ψ s)⁻¹ : (Qbar l)ˣ) : Qbar l)
  red : ∀ g, ‖(W g : Matrix (Fin 2) (Fin 2) (Qbar l)).trace -
    ((θ g : Qbar l) * ((cycBar ℚ Ω l g ^ (e : ℤ) * ψ g : (Qbar l)ˣ) : Qbar l) +
      (((cycBar ℚ Ω l g ^ (e : ℤ) * ψ g)⁻¹ : (Qbar l)ˣ) : Qbar l))‖ < 1
  flag : ∃ (A : ValuationSubring Ω) (χ : G ℚ Ω →* (Qbar l)ˣ) (κ : Fin 2 → ↥(Dec (F := ℚ) A) →* (Qbar l)ˣ),
    (∃ v : HeightOneSpectrum (𝓞 ℚ), IsPlaceOver A v ∧ ((l : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) ∧ Af.KillsMu l χ ∧
    Af.IsFlagOn W (Dec (F := ℚ) A) κ ∧ Ine (F := ℚ) A ≤ θ.ker ∧ ∀ s : ↥(Dec (F := ℚ) A), (s : G ℚ Ω) ∈ Ine (F := ℚ) A →
      κ 0 s = cycBar ℚ Ω l s ^ (e : ℤ) * χ s ∧ κ 1 s = cycBar ℚ Ω l s ^ (-(e : ℤ)) * χ s
  irr : Af.IsIrr ((W.comp (galEmb ℚ K Ω)).comp (cycBar K Ω l).ker.subtype)
def KatoTwo : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (e N : ℕ) (θ ψ : G ℚ Ω →* (Qbar l)ˣ) (W : G ℚ Ω →* GL (Fin 2) (Qbar l)), Used l Ω K e N θ ψ W →
    ∀ (ι : Qbar l ≃+* ℂ) (f : Af.Newform (2 * e + 1)), f.Att ι (Af.tw W (cycBar ℚ Ω l ^ (-(e : ℤ)))) →
      Af.BlochKatoSelmerVanishes l (Loc.colRep (Af.tw W 1)) ∧ Af.BlochKatoSelmerVanishes l (Loc.colRep (Af.tw W θ))
def RigII : Prop :=
  ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
    {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc}
    {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ {r : G ℚ Ω →* GG 3 (PadicAlgCl l)} (_ : D.IsPt U g₁ r), ∀ (ι : Qbar l ≃+* ℂ),
    TypeII D.η r → (∀ W : G ℚ Ω →* GL (Fin 2) (PadicAlgCl l), D.IsExt r W → D.IsModular ι W) → Af.BlochKatoSelmerVanishes l (adRep r)
structure InpZ : Prop extends U3.CohInp where
  lemM : LemmaM
  lemM' : LemmaM'
  lemP : LemmaP
  rigII : RigII
  adK : Af.AdVanishK
  number : Af.CongruenceNumberRankThree
end UpperTheory.V.Z.Kato


