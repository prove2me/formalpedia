-- Prove2me | Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:23.263151+00:00
-- url     : https://prove2.me/theorems/4e9fd703-7468-5b48-8c8c-64fb1f8a32f7
-- title:
--   Is Cris P
-- statement:
--   Definitions and structural lemmas for Is Cris P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsCrisP.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MemLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
def IsEps (e : Per.Fl l) : Prop :=
  e.untilt = 1 ∧ ((frobeniusEquiv (Per.Fl l) l).symm e).untilt ≠ 1
def rootT (e : Per.Fl l) (m : ℕ) : Per.OC l := (((frobeniusEquiv (Per.Fl l) l).symm)^[m] e).untilt
def xi (e : Per.Fl l) : Per.Ainf l :=
  ∑ i ∈ Finset.range l, (Per.tm ((frobeniusEquiv (Per.Fl l) l).symm e)) ^ i
def mu (e : Per.Fl l) : Per.Ainf l := Per.tm e - 1
def aDp (l : ℕ) [Fact l.Prime] : Per.Ainf l →+* Per.BdRp l :=
  (algebraMap (Per.AinfP l) (Per.BdRp l)).comp (algebraMap (Per.Ainf l) (Per.AinfP l))
def phiA (l : ℕ) [Fact l.Prime] : Per.Acris l →+* Per.Acris l := GlobalTheory.CrisMaps.frob l
def sigA (g : Per.Gq l) : Per.Acris l →+* Per.Acris l := GlobalTheory.CrisMaps.gal g
def IsLogA (e : Per.Fl l) (y : Per.Acris l) : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ s : Per.Acris0 l,
    ((n.factorial : ℕ) : Per.AinfP l) * (s : Per.AinfP l) =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : Per.AinfP l) *
        (algebraMap (Per.Ainf l) (Per.AinfP l) (mu e)) ^ (k + 1) ∧
    ∃ z : Per.Acris l, y - algebraMap (Per.Acris0 l) (Per.Acris l) s = ((l : ℕ) : Per.Acris l) ^ r * z
structure IsCrisP (j : Per.Acris l →+* Per.BdRp l) : Prop where
  on0 : ∀ a : Per.Acris0 l, j (algebraMap (Per.Acris0 l) (Per.Acris l) a) =
    algebraMap (Per.AinfP l) (Per.BdRp l) (a : Per.AinfP l)
  bdd : ∀ n : ℕ, ∃ N : ℕ, ∀ x : Per.Acris l, ∃ a : Per.Ainf l,
    Per.ev l n (((l : ℕ) : Per.BdRp l) ^ N * j x) =
      Ideal.Quotient.mk _ (algebraMap (Per.Ainf l) (Per.AinfP l) a)
structure IsSec (o : Om l →+* Per.BdRp l) : Prop where
  th : ∀ x : Om l, Per.θD l (o x) = ((x : Om l) : ℂ_[l])
  z : ∀ z : ℤ_[l], o (algebraMap ℚ_[l] (Om l) (z : ℚ_[l])) = aDp l (Per.zA l z)
section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
structure Core (l : ℕ) [Fact l.Prime] where

  ζ : ℕ → Om l
  ζ_zero : ζ 0 = 1
  ζ_succ : ∀ m, ζ (m + 1) ^ l = ζ m
  ζ_one : ζ 1 ≠ 1
  ε : Per.Fl l
  ε_root : ∀ m, (rootT ε m : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (ζ m)

  o : Om l →+* Per.BdRp l
  o_sec : IsSec o

  j : Per.Acris l →+* Per.BdRp l
  j_cris : IsCrisP j
  ι : Per.Bcris l →+* Per.BdR l
  ι_j : ∀ x : Per.Acris l, ι (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.BdRp l) (Per.BdR l) (j x)

  u : ↥(MaximalUnramifiedExtension l) →+* Per.Bcris l
  ι_u : ∀ c : ↥(MaximalUnramifiedExtension l), ι (u c) = algebraMap (Per.BdRp l) (Per.BdR l) (o (c : Om l))

  t : Per.Acris l
  t_log : IsLogA ε t

  σ : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l)
  σ_root : ∀ (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ), 0 < m → ¬ l ∣ m → c ^ m = 1 → σ c = c ^ l

  χ : GQ l →* ℤ_[l]ˣ
  χ_cyc : ∀ (g : GQ l) (m : ℕ) (x : Om l), x ^ (l ^ m) = 1 → g x = x ^ (PadicInt.toZModPow m (χ g : ℤ_[l])).val
end
end GlobalTheory.MemLoc


