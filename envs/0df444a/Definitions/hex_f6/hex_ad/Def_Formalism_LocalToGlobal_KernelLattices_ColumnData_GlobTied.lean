-- Prove2me | Definitions.hex_f6.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_GlobTied
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T02:01:45.456907+00:00
-- url     : https://prove2.me/theorems/f6ad87cc-8b2d-5483-9b5c-ceb4875e2155
-- title:
--   Glob Tied
-- statement:
--   Definitions and structural lemmas for Glob Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/GlobTied.lean

import Mathlib
import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section Sel
variable {X : Fields} (Pr : Primes X)
def ReadAt (P : HeightOneSpectrum (𝓞 X.E)) : Prop := P ∈ Pr.vGs ∨ ∃ u, P ∈ Pr.vT u
theorem exists_over (X : Fields) (v : HeightOneSpectrum (𝓞 X.F)) :
    ∃ P : HeightOneSpectrum (𝓞 X.E), P.asIdeal.under (𝓞 X.F) = v.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 X.F) (𝓞 X.E)) := FaithfulSMul.algebraMap_injective (𝓞 X.F) (𝓞 X.E)
  have hv := v.isPrime
  obtain ⟨Q, _, hQ, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 X.E))
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  refine ⟨⟨Q, hQ, ?_⟩, hc⟩
  rintro rfl
  exact v.ne_bot (hc ▸ Ideal.comap_bot_of_injective _ hinj)
open Classical in

def selC (v : HeightOneSpectrum (𝓞 X.F)) : HeightOneSpectrum (𝓞 X.E) :=
  if h : ∃ P, ReadAt Pr P ∧ P.asIdeal.under (𝓞 X.F) = v.asIdeal then h.choose
  else (exists_over X v).choose
end Sel
section Fin
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m)
abbrev chr0 (X : Fields) (S : Set ℕ) : Chr X.F X.E X.K := ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)
def cstC (n : ℕ) : LocCst X (rowSG Pr sel (mu0 X.F X.E X.K S)) :=
  { ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) (ciMuq Gc (chr0 X S)) with A := n, B := n, sharp := true }
abbrev idxC (m2 : ℕ) : ChIdx X Pr R (QE sel (chr0 X S)) := oneIdx Λ (QE sel (chr0 X S)) m2
abbrev alC (m2 : ℕ) : ∀ j, j ≤ m2 + 1 → (idxC Λ sel S m2).β j := oneAl Λ sel (mu0 X.F X.E X.K S) m2
structure DepthOk (n m2 : ℕ) : Prop where
  deep : ∀ A' B', n ≤ A' → n ≤ B' → ∀ i, i < m2 → ∀ P : rowSG Pr sel (mu0 X.F X.E X.K S),
    E1at Ch sel _ { cstC Ch sel S Gc n with A := A', B := B' } i P 1 1 = E1at Ch sel _ (cstC Ch sel S Gc n) i P 1 1
  xiSupp : ∀ i, i < m2 → ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x : HomE X.E (R.N i) (R.N (i + 1))),
    XiAt Ch sel _ (cstC Ch sel S Gc n) i P 1 1 x ≠ 0 → ∀ s l, IntAt P.1 ((qOf P.1 : X.E) ^ n * x (Pi.single s 1) l)
  xiInv : ∀ i, i < m2 → ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x z : HomE X.E (R.N i) (R.N (i + 1))),
    (∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ n)⁻¹ * z (Pi.single s 1) l)) →
      XiAt Ch sel _ (cstC Ch sel S Gc n) i P 1 1 (x + z) = XiAt Ch sel _ (cstC Ch sel S Gc n) i P 1 1 x
  psiSuppX : ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))),
    PsiAt Ch sel _ (cstC Ch sel S Gc n) m2 P 1 x₀ y' ≠ 0 → ∀ s l, IntAt P.1 ((qOf P.1 : X.E) ^ n * x₀ (Pi.single s 1) l)
  psiInvX : ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x₀ z : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))),
    (∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ n)⁻¹ * z (Pi.single s 1) l)) →
      PsiAt Ch sel _ (cstC Ch sel S Gc n) m2 P 1 (x₀ + z) y' = PsiAt Ch sel _ (cstC Ch sel S Gc n) m2 P 1 x₀ y'
open Classical in

def PsiInvY (n m2 : ℕ) : Prop :=
  ∀ (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' z : Sp X.E (R.N (m2 + 1))),
    (∀ i, IntAt P.1 (((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 0 else (cstC Ch sel S Gc n).M))⁻¹ * z i)) →
      PsiAt Ch sel _ (cstC Ch sel S Gc n) m2 P 1 x₀ (y' + z) = PsiAt Ch sel _ (cstC Ch sel S Gc n) m2 P 1 x₀ y'
variable (R) in

def PrInt (m2 : ℕ) : Prop :=
  ∀ j, j ≤ m2 + 1 → ∀ P : rowSG Pr sel (mu0 X.F X.E X.K S), prCat (Pr := Pr) true j P.1 (1 : AutY X R j) ≤ GLint X.E (R.N j) P.1
structure GlobTied : Prop where
  weil : Ch.WeilTied Gc.σ₀ Gc.xi0
  xi : ∀ w ∈ Pr.vGs, IntAt w Gc.xi0 ∧ redP w Gc.xi0 ≠ 0
  mu : ∀ (j : Fin R.m) (w : {w // w ∈ Pr.vGs}) (x : X.Eˣ) (y : 𝓞 X.E) (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ), (x : X.E) = (y : X.E) →
    (c : 𝓞 X.E ⧸ w.1.asIdeal) = Ideal.Quotient.mk w.1.asIdeal y →
    (((Gc.mu0 j).locK w.1 x : ℂˣ) : ℂ) = Gc.σ₀ (((Ch.chi j w c)⁻¹ : X.Kˣ) : X.K)
  val : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
    ∃ y : X.K, Gc.σ₀ y = ((((Gc.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹
structure IdxHyp (n m2 : ℕ) : Prop where
  zero : Λ 0 = colLev Ch 0
  depth : DepthOk Ch sel S Gc n m2
  one : OneCosetSym Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) Λ m2
  nonvan : NonVanSym Ch sel (mu0 X.F X.E X.K S) (cstC Ch sel S Gc n) m2
  psiInv : PsiInvY Ch sel S Gc n m2
  prInt : PrInt (Pr := Pr) R sel S m2
end Fin
section Dat
variable (d : ColDat) (S : Set ℕ)
def globD (m0 : Fin d.R.m → Formalism.L2.Host.HChar d.X.E) : ChGlob d.X d.R.m := ⟨d.σ₀, d.host.xi0, m0⟩
abbrev selD : HeightOneSpectrum (𝓞 d.X.F) → HeightOneSpectrum (𝓞 d.X.E) := selC d.Pr
abbrev cstD (m0 : Fin d.R.m → Formalism.L2.Host.HChar d.X.E) (n : ℕ) : LocCst d.X (rowSG d.Pr (selD d) (mu0 d.X.F d.X.E d.X.K S)) :=
  cstC d.Ch (selD d) S (globD d m0) n
abbrev idxD (m2 : ℕ) : ChIdx d.X d.Pr d.R (QE (selD d) (chr0 d.X S)) := idxC d.lev (selD d) S m2
abbrev alD (m2 : ℕ) : ∀ j, j ≤ m2 + 1 → (idxD d S m2).β j := alC d.lev (selD d) S m2
end Dat
end Formalism.L2.Ker


