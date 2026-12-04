-- Prove2me | Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:04:11.215122+00:00
-- url     : https://prove2.me/theorems/250abeb1-50e3-5681-97ba-bf19423d4da9
-- title:
--   Adm St
-- statement:
--   Definitions and structural lemmas for Adm St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AdmSt.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def Fil (a : ℤ) : Set P.R.BdR := ((P.PD (botExt l)).Fil a : Set P.R.BdR)
def fr (l : ℕ) [Fact l.Prime] (m : ℕ) : ↥(MaximalUnramifiedExtension l) →+* ↥(MaximalUnramifiedExtension l) := ((frobUr l ^ m : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l)) : ↥(MaximalUnramifiedExtension l) →+* ↥(MaximalUnramifiedExtension l))
def kd : ↥(MaximalUnramifiedExtension l) →+* P.R.BdR := (algebraMap (Om l) P.R.BdR).comp (algebraMap ↥(MaximalUnramifiedExtension l) (Om l))
def ks : ↥(MaximalUnramifiedExtension l) →+* Bst P := (Polynomial.C : P.R.B →+* Bst P).comp (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)
def ev (m : ℕ) (b : P.R.B) : P.R.BdR := P.ιB (P.φB^[m] b)
def tz (a : ℤ) : P.R.BdR := P.ιB (((isUnit_tB P).unit ^ a : P.R.Bˣ) : P.R.B)
variable {n : Type} [Fintype n] [DecidableEq n]
def UnitM (U : GL n P.R.BdR) : Prop :=
  (∀ i j, (U : Matrix n n P.R.BdR) i j ∈ Fil P 0) ∧ ∀ i j, ((U⁻¹ : GL n P.R.BdR) : Matrix n n P.R.BdR) i j ∈ Fil P 0
variable {K : FinExt l}
structure IsRat (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) : Prop where

  pos : 0 < r

  le : ∀ c : ↥(MaximalUnramifiedExtension l), fr l r c = c → (c : Om l) ∈ K.1

  rat : ∀ g i j, fr l r ((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j) = (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j

  cont : ∀ i j, Continuous fun g => (((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l)
def matD (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) (m : ℕ) (g : ↥(GK K)) : Matrix n n P.R.BdR :=
  (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map fun c => kd P (fr l m c)
def AdmDR (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) : Prop :=
  ∀ m : ℕ, ∃ Q : GL n P.R.BdR, ∀ g : ↥(GK K),
    matD P ρ m g * (Q : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) = Q
def Framed {r : ℕ} (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) (w : Fin r → n → ℤ) : Prop :=
  ∀ m : Fin r, ∃ U : GL n P.R.BdR, UnitM P U ∧ ∀ g : ↥(GK K),
    matD P ρ m g * (U : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) =
      (U : Matrix n n P.R.BdR) * Matrix.diagonal fun j =>
        algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ w m j : ℚ_[l]ˣ) : ℚ_[l])
def AdmSt (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) : Prop :=
  ∃ (K' : FinExt l) (hK : K.1 ≤ K'.1) (Q : GL n (Bst P)), ∀ g : ↥(GK K'),
    (ρ ⟨g, GK_le hK g.2⟩ : Matrix n n ↥(MaximalUnramifiedExtension l)).map (ks P) *
      (Q : Matrix n n (Bst P)).map (actSt P (g : GQ l)) = Q
def Splits (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)) : Prop :=
  ∃ (s : Finset n) (p : GL n ↥(MaximalUnramifiedExtension l)), s.Nonempty ∧ s ≠ Finset.univ ∧
    (∀ i j, fr l r ((p : Matrix n n ↥(MaximalUnramifiedExtension l)) i j) = (p : Matrix n n ↥(MaximalUnramifiedExtension l)) i j) ∧
    ∀ g i j, i ∉ s → j ∈ s → ((p⁻¹ * ρ g * p : GL n ↥(MaximalUnramifiedExtension l)) : Matrix n n ↥(MaximalUnramifiedExtension l)) i j = 0
def eps {α : Type} [DecidableEq α] (x y z : α) : ℤ := if z = x then -1 else if z = y then 1 else 0
variable {P} in

def Plus {AI : LocAinf l P} (T : LocTied l P AI) (b : P.R.B) : Prop :=
  ∃ (N : ℕ) (x : Formalism.Per.Acris l), T.eB ((l : P.R.B) ^ N * b) = algebraMap (Formalism.Per.Acris l) (Formalism.Per.Bcris l) x
end GlobalTheory.PMon
end


