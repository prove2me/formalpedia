-- Prove2me | Definitions.hex_88.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdditiveCharacterOneNe
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdditiveCharacterOneNe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:24:18.586103+00:00
-- url     : https://prove2.me/theorems/885bc4fb-d7fd-5397-a48b-5d9df59d688c
-- title:
--   Additive Character One Ne
-- statement:
--   Definitions and structural lemmas for Additive Character One Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdditiveCharacterOneNe.lean

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_8d.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_LocalOrderMatrix
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.MatchCompare
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open GlobalTheory.IndefiniteRowSideFullHecke.LocalOrderMatrix
def ordTop (R : Ranks) (s : ℕ) (hm : R.m = s + 2) :
    Ix (Fin R.k ⊕ Fin (s + 1)) (Fin R.t) (s + 2) ⊕ Unit ≃ Fin (R.N R.m) :=
  (((ordZ R s hm).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv).trans
    (finCongr (by have := N_m_succ R; omega))
def joinRow {E : Type} [Field E] (R : Ranks) {n : ℕ} (x' : (Fin n → E) →ₗ[E] (Fin (R.N R.m - 1 + 0) → E))
    (η : (Fin n → E) →ₗ[E] E) : (Fin n → E) →ₗ[E] (Fin (R.N R.m) → E) :=
  LinearMap.pi fun i => if h : i.1 < R.N R.m - 1 + 0 then LinearMap.proj (⟨i.1, h⟩ : Fin (R.N R.m - 1 + 0)) ∘ₗ x' else η
section Concl
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu)
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (ι : X.E →+* k) {s : ℕ} (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k)
end Concl
section Arith
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Arith
section Hyp
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu)
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (ι : X.E →+* k) {s : ℕ} (S : SymData k s R.k)
def TailTrivial (P : HeightOneSpectrum (𝓞 X.E)) : Prop :=
  ∀ i, R.m ≤ i → ∀ a : X.Eˣ, IsUnit (redP P (a : X.E)) → S.μ (i + 1) (Units.map ι.toMonoidHom a) = 1
end Hyp
section Trunc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s κ : ℕ} (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t]
def trunc : SymData k s κ :=
  { S with
    μ := fun j => if j ≤ s + 2 then S.μ j else 1
    tame := fun j => by
      split_ifs
      · exact S.tame j
      · exact fun _ _ => rfl }
variable [MeasurableSpace k] [BorelSpace k] (ν : Measure k)
end Trunc
section Ext
variable {E K K' : Type} [Field E] [NumberField E] [StarRing E] [Field K] [Field K'] (φ : K →+* K')
  {P : HeightOneSpectrum (𝓞 E)}
end Ext
section Reparam
variable (X : Fields) (K' : Type) [Field K'] [NumberField K']
abbrev extFields : Fields where
  F := X.F
  E := X.E
  K := K'
  starK := starRingOfComm
  Tau := Empty
  emb := Empty.elim
def onePrimes (π : 𝓞 X.E) : Primes (extFields X K') where
  cond := 0
  g := 0
  piG := fun _ => X.conjO π
  Word := Empty
  T := Empty.elim
  piT := Empty.elim
variable {X K'} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (φ : X.K →+* K') (π : 𝓞 X.E)
def extChars : Chars (extFields X K') (onePrimes X K' π) R.m where
  psi0 := fun w => (φ : X.K →* K').compAddChar (psi0P Ch w.1)
  chi := fun j w => (Units.map (φ : X.K →* K')).comp (chiP Ch w.1 j)
  muVal := 1
  etaVal := 1
variable {π} {P : HeightOneSpectrum (𝓞 X.E)}
variable (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ} (mu : Tup X.F X.E X.K S₀)
  (cst : LocCst X (rowSG Pr sel mu)) (P : rowSG Pr sel mu) (z : K')
def extCst (π : 𝓞 X.E) : LocCst (extFields X K') (rowSG (onePrimes X K' π) sel (mu0 X.F X.E K' S₀)) where
  psi := fun _ a => φ (cst.psi P a)
  D := fun _ => 1
  sq := fun _ => z
  muq := fun j _ => φ (cst.muq j P)
  A := cst.A
  B := cst.B
  M := 1
  sharp := true
variable {P} (hP : P.1 ∈ Pr.vGs) (hs : cst.sharp = true) (hq : (qOf P.1 : X.E) ≠ 0) (hP' : P.1 ∈ (onePrimes X K' π).vGs)
end Reparam
end GlobalTheory.MatchCompare


