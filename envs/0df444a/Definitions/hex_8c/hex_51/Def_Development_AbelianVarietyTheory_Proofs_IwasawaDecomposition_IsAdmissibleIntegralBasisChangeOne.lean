-- Prove2me | Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:20.112452+00:00
-- url     : https://prove2.me/theorems/8c5180b2-a482-57c1-bfac-f8c2e277d389
-- title:
--   Is Admissible Integral Basis Change One
-- statement:
--   Definitions and structural lemmas for Is Admissible Integral Basis Change One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAdmissibleIntegralBasisChangeOne.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartz
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Pr) in

def admitted (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (h : AutY X R j) : Prop :=
  (P ∈ Pr.vGs → h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P)) ∧ (P ∉ Pr.vGs → Between j P h)
def nfMat {E : Type} [Field E] (n c : ℕ) (q : E) (e : Fin c → ℤ) (z : Fin n → E) : Matrix (Fin (n + c)) (Fin (n + c)) E :=
  fun l s => if hs : s.1 < n then (if l = s then 1 else 0)
    else q ^ e ⟨s.1 - n, by omega⟩ * ((if l = s then 1 else 0) + if s.1 = n then Loc.inX E n c z l else 0)
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
abbrev CAt (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) : Subgroup (AutY X R j) :=
  Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) h
def ChiMul (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) : Prop :=
  (∀ r ∈ CAt sel mu cst j P h, chiInv Ch sel mu cst j P h r ≠ 0) ∧
    ∀ r ∈ CAt sel mu cst j P h, ∀ r' ∈ CAt sel mu cst j P h,
      chiInv Ch sel mu cst j P h (r * r') = chiInv Ch sel mu cst j P h r * chiInv Ch sel mu cst j P h r'
def ChiTriv (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) : Prop :=
  ∀ r ∈ CAt sel mu cst j P h, r ∈ Loc.fixX X.E (R.N j) (cOf R j) → chiInv Ch sel mu cst j P h r = 1
def GrpG (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (lev : Lev (𝓞 X.E ⧸ P.1.asIdeal) X.K (R.N j)) : Prop :=
  ∀ hbar : GL (Fin (R.N j)) (𝓞 X.E ⧸ P.1.asIdeal), hbar ∈ lev.H ↔ ∃ g ∈ prCat (Pr := Pr) cst.sharp j P.1 h,
    ∀ x ∈ stdAt X.E (R.N j) P.1, redV P.1 (g x) = hbar.1.mulVec (redV P.1 x)
def ChrG (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (lev : Lev (𝓞 X.E ⧸ P.1.asIdeal) X.K (R.N j)) : Prop :=
  ∀ (hbar : ↥lev.H) (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) (r : AutY X R j), r ∈ CAt sel mu cst j P h →
    (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g x)) →
    (∀ x ∈ stdAt X.E (R.N j) P.1, redV P.1 (g x) = hbar.1.1.mulVec (redV P.1 x)) →
    ((lev.lam hbar : X.Kˣ) : X.K) = chiInv Ch sel mu cst j P h r
def GrpQ (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (lev : LevI X.E X.K (R.N j) P.1) : Prop :=
  lev.H = (prCat (Pr := Pr) cst.sharp j P.1 h).subgroupOf (GLint X.E (R.N j) P.1)
def ChrQ (j : ℕ) (P : rowSG Pr sel mu) (h : AutY X R j) (lev : LevI X.E X.K (R.N j) P.1) : Prop :=
  ∀ (g : ↥lev.H) (r : AutY X R j), r ∈ CAt sel mu cst j P h →
    (∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (g.1.1 x)) →
    ((lev.lam g : X.Kˣ) : X.K) = chiInv Ch sel mu cst j P h r
end GlobalTheory.Mem.Col2.IdxEx
end


