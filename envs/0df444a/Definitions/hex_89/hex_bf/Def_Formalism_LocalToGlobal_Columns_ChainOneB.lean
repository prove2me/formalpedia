-- Prove2me | Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
-- name    : Formalism_LocalToGlobal_Columns_ChainOneB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:02:22.06384+00:00
-- url     : https://prove2.me/theorems/89bfdfb0-e2ad-5b85-a87f-f5c188340b0b
-- title:
--   Chain One B
-- statement:
--   Definitions and structural lemmas for Chain One B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneB.lean

import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Core
open Classical in

def ocbChiV {k : Type} [Field k] (χ : kˣ →* ℂˣ) (x : k) : ℂ := if h : x = 0 then 0 else ((χ (Units.mk0 x h) : ℂˣ) : ℂ)
def ocbEnt {k : Type} [Field k] {A B : ℕ} (k₀ cA nA cB nB : ℕ) (x : (Fin A → k) →ₗ[k] (Fin B → k)) (p p' : ℕ) : k :=
  Loc.atN (x (Loc.eN k A (LocE.fIdx k₀ cA nA p'))) (LocE.fIdx k₀ cB nB p)
def ocbAllow (k₀ m t N p p' : ℕ) : Prop :=
  if p' < k₀ then p < p' ∨ (k₀ ≤ p ∧ p < k₀ + (m / 2 - 1))
  else if p' < k₀ + m - 1 then (k₀ ≤ p ∧ p < p') ∨ (m / 2 < p' + 1 - k₀ ∧ p < k₀)
  else p < k₀ + m - 1 ∨ (p < N ∧ (p - (k₀ + m - 1)) / t ≤ (p' - (k₀ + m - 1)) / t)
open Classical in

def ocbPhiS {k : Type} [Field k] (ψ₀ : AddChar k ℂ) (χ : ℕ → kˣ →* ℂˣ) (k₀ m t j n' c n : ℕ) : Loc.SF k ℂ (n' + (c + 1)) (n + c) :=
  fun x =>
    let M := ocbEnt k₀ (c + 1) n' c n x
    let r := k₀ + m - 1
    let a := r + (j - 1) * t
    if (∀ p', p' < r → M p' p' = 1) ∧ (∀ p p', p < n + c → p' < a → p ≠ p' → M p p' ≠ 0 → ocbAllow k₀ m t a p p')
    then ψ₀ (∑ i ∈ Finset.range (r - 1), M i (i + 1)) *
        (∏ i ∈ Finset.range (j - 1),
          ocbChiV (χ i) (Matrix.det (Matrix.of fun s s' : Fin t => M (r + i * t + s.1) (r + i * t + s'.1)))) *
        (ocbChiV (χ (j - 1)) (Matrix.det (Matrix.of fun s s' : Fin a => M s.1 s'.1)))⁻¹
    else 0
def ocbInJS {k : Type} [Field k] (k₀ m t c n : ℕ) (κ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) : Prop :=
  (∀ p', p' < k₀ + m - 1 → ocbEnt k₀ c n c n κ.toLinearMap p' p' = 1) ∧
    ∀ p p', p < n + c → p' < n + c → p ≠ p' → ocbEnt k₀ c n c n κ.toLinearMap p p' ≠ 0 → ocbAllow k₀ m t (n + c) p p'
def ocbNe {k : Type} [Field k] [Fintype k] (ψ₀ : AddChar k ℂ) (χ : ℕ → kˣ →* ℂˣ) (k₀ m t j n' c n : ℕ)
    (h : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) : Prop :=
  ∃ xj : (Fin n' → k) →ₗ[k] (Fin n → k),
    Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) (fun u => ψ₀ u) Finset.univ 1
      (Loc.om (fun _ => 1) (fun _ => 0) 1 (LinearEquiv.refl k _) h (ocbPhiS ψ₀ χ k₀ m t j n' c n)) xj ≠ 0
def ocbIn {k : Type} [Field k] (k₀ m t c n : ℕ) (h : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) : Prop :=
  ∃ ρ ∈ Loc.R1 k n c, ∃ κ, ocbInJS k₀ m t c n κ ∧ h = ρ * κ
def ocbRanks (k₀ m t j n' c n : ℕ) : Prop :=
  1 ≤ k₀ ∧ Even m ∧ 4 ≤ m ∧ 1 ≤ j ∧ j ≤ m - 2 ∧ c = m - 1 - j ∧
    n' + (c + 1) = k₀ + m - 1 + (j - 1) * t ∧ n + c = k₀ + m - 1 + j * t
def ResidueFieldUnfoldingSupport : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ₀ : AddChar k ℂ) (χ : ℕ → kˣ →* ℂˣ) (k₀ m t j n' c n : ℕ), ψ₀ ≠ 1 → ocbRanks k₀ m t j n' c n →
    ∀ h : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k), ocbNe ψ₀ χ k₀ m t j n' c n h → ocbIn k₀ m t c n h
def ResidueFieldUnfoldingNonzero : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ₀ : AddChar k ℂ) (χ : ℕ → kˣ →* ℂˣ) (k₀ m t j n' c n : ℕ), ψ₀ ≠ 1 → ocbRanks k₀ m t j n' c n →
    ∃ xj : (Fin n' → k) →ₗ[k] (Fin n → k),
      Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) (fun u => ψ₀ u) Finset.univ 1 (ocbPhiS ψ₀ χ k₀ m t j n' c n) xj ≠ 0
end Core
section Red
variable {E : Type} [Field E] [NumberField E]
def ocbIsRed (P : HeightOneSpectrum (𝓞 E)) (q n c : ℕ) (h₀ : Sp E (n + c) ≃ₗ[E] Sp E (n + c))
    (hbar : (Fin (n + c) → 𝓞 E ⧸ P.asIdeal) ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin (n + c) → 𝓞 E ⧸ P.asIdeal)) : Prop :=
  ∀ l s, l < n + c → s < n + c →
    IntAt P (Loc.atN (h₀ (Loc.eN E (n + c) s)) l * (q : E) ^ (LocE.scE n (fun i => i + 1) s - LocE.scE n (fun i => i + 1) l)) ∧
      Loc.atN (hbar (Loc.eN (𝓞 E ⧸ P.asIdeal) (n + c) s)) l =
        redP P (Loc.atN (h₀ (Loc.eN E (n + c) s)) l * (q : E) ^ (LocE.scE n (fun i => i + 1) s - LocE.scE n (fun i => i + 1) l))
end Red
section Glob
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
structure OcbBase (m2 : ℕ) : Prop where
  hX : X.Ok
  hPr : Pr.Ok
  hCh : Ch.Ok
  hm : R.m = m2 + 2
  cst_ok : cst.Ok
  sharp : cst.sharp = true
  psi0 : ∀ (P : rowSG Pr sel mu) (a : X.E), P.1 ∈ Pr.vGs → IntAt P.1 a →
    cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a)
  depthG : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → cst.D P = 1
def ocbPsiC (σ : X.K →+* ℂ) (P : HeightOneSpectrum (𝓞 X.E)) : AddChar (𝓞 X.E ⧸ P.asIdeal) ℂ :=
  (σ : X.K →* ℂ).compAddChar (psi0P Ch P)
def ocbChiC (σ : X.K →+* ℂ) (P : HeightOneSpectrum (𝓞 X.E)) (i : ℕ) : (𝓞 X.E ⧸ P.asIdeal)ˣ →* ℂˣ :=
  (Units.map (σ : X.K →* ℂ)).comp (chiP Ch P i)
def ocbNeAt (σ : X.K →+* ℂ) (i : ℕ) (P : HeightOneSpectrum (𝓞 X.E))
    (hbar : (Fin (R.N (i + 1) + cOf R (i + 1)) → 𝓞 X.E ⧸ P.asIdeal) ≃ₗ[𝓞 X.E ⧸ P.asIdeal] (Fin (R.N (i + 1) + cOf R (i + 1)) → 𝓞 X.E ⧸ P.asIdeal)) :
    Prop :=
  @ocbNe (𝓞 X.E ⧸ P.asIdeal) (resField P) (resFintype P) (ocbPsiC Ch σ P) (ocbChiC Ch σ P) R.k R.m R.t (i + 1) (R.N i) (cOf R (i + 1))
    (R.N (i + 1)) hbar
variable (R) in

def ocbInAt (i : ℕ) (P : HeightOneSpectrum (𝓞 X.E))
    (hbar : (Fin (R.N (i + 1) + cOf R (i + 1)) → 𝓞 X.E ⧸ P.asIdeal) ≃ₗ[𝓞 X.E ⧸ P.asIdeal] (Fin (R.N (i + 1) + cOf R (i + 1)) → 𝓞 X.E ⧸ P.asIdeal)) :
    Prop :=
  @ocbIn (𝓞 X.E ⧸ P.asIdeal) (resField P) R.k R.m R.t (cOf R (i + 1)) (R.N (i + 1)) hbar
def NonvanishingGivesLatticeRepresentative (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → ∀ h : AutY X R (i + 1),
    FiniteSumNonzeroLargeDepth Ch sel mu cst i P 1 h →
      ∃ ρ ∈ Loc.R1 X.E (R.N (i + 1)) (cOf R (i + 1)), ∃ h₀ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1),
        h = ρ * h₀ ∧ FiniteSumNonzeroLargeDepth Ch sel mu cst i P 1 h₀
def ReductionExistsInLatticeStabilizer (σ : X.K →+* ℂ) (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs →
    ∀ h₀ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1),
      (∃ hbar, ocbIsRed P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) h₀ hbar) ∧
      ∀ hbar, ocbIsRed P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) h₀ hbar →
        (FiniteSumNonzeroLargeDepth Ch sel mu cst i P 1 h₀ ↔ ocbNeAt Ch σ i P.1 hbar)
def LiftFromResidueParabolicProduct (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ i, i < m2 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs →
    ∀ h₀ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) (i + 1) P.1), ∀ hbar, ocbIsRed P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) h₀ hbar →
      ocbInAt R i P.1 hbar → SameDC (Pr := Pr) cst.sharp (i + 1) P.1 1 h₀
def OcbPatSubJ (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ j, j ≤ m2 + 1 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → ∀ κ ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P.1),
    (∀ p', p' < R.r → redP P.1 (LocE.entB (qOf P.1) R.k (cOf R j) (R.N j) (cOf R j) (R.N j) (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p' p') = 1) →
    (∀ p p', p < R.N j + cOf R j → p' < R.r → p ≠ p' →
      (R.r ≤ p ∨ symIdx R.k R.rS p' < symIdx R.k R.rS p ∨ (p' = R.k + R.rS ∧ p < R.k)) →
      redP P.1 (LocE.entB (qOf P.1) R.k (cOf R j) (R.N j) (cOf R j) (R.N j) (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p p') = 0) →
    (∀ p p', R.r ≤ p' → p' < R.N j + cOf R j → p < R.N j + cOf R j → (p' - R.r) / R.t < (p - R.r) / R.t →
      redP P.1 (LocE.entB (qOf P.1) R.k (cOf R j) (R.N j) (cOf R j) (R.N j) (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p p') = 0) →
    κ ∈ Jat (Pr := Pr) true j P.1
def OcbLamChar (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ j, j ≤ m2 + 1 → ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs →
    LamGBSChar P.1 (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.rS R.r R.t j (R.N j) (cOf R j)
end Glob
section Ent
variable {κ K : Type} [CommRing κ] [Field K] {N : ℕ}
def ocbM (hbar : GL (Fin N) κ) (p p' : ℕ) : κ := if h : p < N ∧ p' < N then hbar.1 ⟨p, h.1⟩ ⟨p', h.2⟩ else 0
def ocbXAllow (k₀ rS j t p p' : ℕ) : Prop :=
  if p' < k₀ then p < p' ∨ (k₀ ≤ p ∧ p + rS + 2 ≤ k₀ + j)
  else if p' < k₀ + j then (k₀ ≤ p ∧ p < p') ∨ (p < k₀ ∧ k₀ + j < p' + rS + 1)
  else p < k₀ + j ∨ (p - (k₀ + j)) / t ≤ (p' - (k₀ + j)) / t
def ocbXPat (k₀ rS j t : ℕ) (hbar : GL (Fin N) κ) : Prop :=
  (∀ p, p < k₀ + j → ocbM hbar p p = 1) ∧ ∀ p p', p < N → p' < N → p ≠ p' → ocbM hbar p p' ≠ 0 → ocbXAllow k₀ rS j t p p'
open Classical in

def ocbChiK (χ : κˣ →* Kˣ) (x : κ) : K := if h : IsUnit x then ((χ h.unit : Kˣ) : K) else 0
def ocbXLam (ψ₀ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (k₀ j t : ℕ) (hbar : GL (Fin N) κ) : K :=
  ψ₀ (∑ i ∈ Finset.range (k₀ - 1), ocbM hbar i (i + 1) + ∑ i ∈ Finset.range (j - 1), ocbM hbar (k₀ + i) (k₀ + i + 1)) *
    ∏ i ∈ Finset.range j,
      ocbChiK (χ i) (Matrix.det (Matrix.of fun s s' : Fin t => ocbM hbar (k₀ + j + i * t + s.1) (k₀ + j + i * t + s'.1)))
end Ent
section Lev
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def OcbGrpGLoc (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ j, j ≤ m2 + 1 → ∀ (w : {w // w ∈ Pr.vGs}) (hbar : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)),
    (∃ g ∈ prCat (Pr := Pr) cst.sharp j w.1 (1 : AutY X R j),
      ∀ x ∈ stdAt X.E (R.N j) w.1, redV w.1 (g x) = hbar.1.mulVec (redV w.1 x)) ↔ ocbXPat R.k R.rS j R.t hbar
open Classical in

def OcbChrGLoc (m2 : ℕ) : Prop :=
  OcbBase Ch sel mu cst m2 → ∀ j, j ≤ m2 + 1 → ∀ (w : {w // w ∈ Pr.vGs}) (hbar : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal))
    (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) (r : AutY X R j),
    r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) (1 : AutY X R j) →
    (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g x)) →
    (∀ x ∈ stdAt X.E (R.N j) w.1, redV w.1 (g x) = hbar.1.mulVec (redV w.1 x)) →
    chiInv Ch sel mu cst j ⟨w.1, Finset.mem_union_left _ w.2⟩ (1 : AutY X R j) r = ocbXLam (psi0P Ch w.1) (chiP Ch w.1) R.k j R.t hbar
structure OcbLevIs (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (m2 : ℕ) : Prop where
  H : ∀ j, j ≤ m2 + 1 → ∀ (w : {w // w ∈ Pr.vGs}) (hbar : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)),
    hbar ∈ (Λ j w).H ↔ ocbXPat R.k R.rS j R.t hbar
  lam : ∀ j, j ≤ m2 + 1 → ∀ (w : {w // w ∈ Pr.vGs}) (hbar : ↥(Λ j w).H),
    (((Λ j w).lam hbar : X.Kˣ) : X.K) = ocbXLam (psi0P Ch w.1) (chiP Ch w.1) R.k j R.t hbar.1
variable {Ch sel mu cst}
end Lev
end Formalism.L2.Col


