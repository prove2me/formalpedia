-- Prove2me | Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:09.751048+00:00
-- url     : https://prove2.me/theorems/426729e9-f94f-5b72-b99c-a6a0116df3fe
-- title:
--   Ker Equiv Stmt
-- statement:
--   Definitions and structural lemmas for Ker Equiv Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivStmt.lean

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
section LocLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
def XiLaw (i : ℕ) (al : L.β i) (be : L.β (i + 1)) : Prop :=
  ∀ (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) (h : ↥(L.levG i al ⟨P.1, hP⟩).H) (h' : ↥(L.levG (i + 1) be ⟨P.1, hP⟩).H)
    (κ : ↥(GLint X.E (R.N i) P.1)) (κ' : ↥(GLint X.E (R.N (i + 1)) P.1)),
    (∀ x ∈ stdAt X.E (R.N i) P.1, redV P.1 (κ.1 x) = (h.1⁻¹).1.mulVec (redV P.1 x)) →
    (∀ x ∈ stdAt X.E (R.N (i + 1)) P.1, redV P.1 (κ'.1 x) = (h'.1⁻¹).1.mulVec (redV P.1 x)) →
    ∀ y : HomE X.E (R.N i) (R.N (i + 1)),
      rhoS Ch sel mu i P (LinearEquiv.det κ.1 : X.Eˣ) * rhoT Ch sel mu i P (LinearEquiv.det κ'.1 : X.Eˣ) *
          XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (κ'.1.symm.toLinearMap ∘ₗ y ∘ₗ κ.1.toLinearMap) =
        (((L.levG (i + 1) be ⟨P.1, hP⟩).lam h' : X.Kˣ) : X.K) * ((((L.levG i al ⟨P.1, hP⟩).lam h)⁻¹ : X.Kˣ) : X.K) *
          XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) y
end LocLaw
section LocLawPsi
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
def PsiLaw (m2 : ℕ) (al : L.β m2) (b : L.β (m2 + 1)) : Prop :=
  ∀ (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) (h₀ : ↥(L.levG m2 al ⟨P.1, hP⟩).H) (h : ↥(L.levG (m2 + 1) b ⟨P.1, hP⟩).H)
    (κ₀ : ↥(GLint X.E (R.N m2) P.1)) (κ : ↥(GLint X.E (R.N (m2 + 1)) P.1)),
    (∀ x ∈ stdAt X.E (R.N m2) P.1, redV P.1 (κ₀.1 x) = (h₀.1⁻¹).1.mulVec (redV P.1 x)) →
    (∀ x ∈ stdAt X.E (R.N (m2 + 1)) P.1, redV P.1 (κ.1 x) = (h.1⁻¹).1.mulVec (redV P.1 x)) →
    ∀ (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' : Sp X.E (R.N (m2 + 1))),
      rhoS Ch sel mu m2 P (LinearEquiv.det κ₀.1 : X.Eˣ) * rhoT Ch sel mu m2 P (LinearEquiv.det κ.1 : X.Eˣ) *
          PsiAt Ch sel mu cst m2 P (L.h m2 al P) (κ.1.symm.toLinearMap ∘ₗ x₀ ∘ₗ κ₀.1.toLinearMap) (κ.1.symm y') =
        (((L.levG (m2 + 1) b ⟨P.1, hP⟩).lam h : X.Kˣ) : X.K) * ((((L.levG m2 al ⟨P.1, hP⟩).lam h₀)⁻¹ : X.Kˣ) : X.K) *
          PsiAt Ch sel mu cst m2 P (L.h m2 al P) x₀ y'
end LocLawPsi
end Formalism.L2.Ker


