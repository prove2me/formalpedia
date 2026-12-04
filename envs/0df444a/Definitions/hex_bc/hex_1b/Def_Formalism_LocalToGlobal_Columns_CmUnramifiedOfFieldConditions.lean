-- Prove2me | Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
-- name    : Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:52:14.649661+00:00
-- url     : https://prove2.me/theorems/bc1b0332-cc6c-58f8-8f41-f02b1175d532
-- title:
--   Cm Unramified Of Field Conditions
-- statement:
--   Definitions and structural lemmas for Cm Unramified Of Field Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id


set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Frame
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
structure FrameAt (w : HeightOneSpectrum (𝓞 K)) (N : Submodule (𝓞 K) V) {n : ℕ}
    (β : V → (Fin n → 𝓞 K ⧸ w.asIdeal)) : Prop where
  add : ∀ x ∈ localization₂ w.asIdeal N, ∀ y ∈ localization₂ w.asIdeal N, β (x + y) = β x + β y
  smul : ∀ (a : 𝓞 K), ∀ x ∈ localization₂ w.asIdeal N, β (a • x) = Ideal.Quotient.mk w.asIdeal a • β x
  off : ∀ x, x ∉ localization₂ w.asIdeal N → β x = 0
  surj : ∀ c, ∃ x ∈ N, β x = c
  ker : ∀ x ∈ N, β x = 0 → x ∈ w.asIdeal • N
structure LinOn (w : HeightOneSpectrum (𝓞 K)) (N : Submodule (𝓞 K) V) {A : Type} [AddCommGroup A]
    [Module (𝓞 K ⧸ w.asIdeal) A] (g : V → A) : Prop where
  add : ∀ x ∈ N, ∀ y ∈ N, g (x + y) = g x + g y
  smul : ∀ (a : 𝓞 K), ∀ x ∈ N, g (a • x) = Ideal.Quotient.mk w.asIdeal a • g x
namespace LinOn
variable {w : HeightOneSpectrum (𝓞 K)} {N : Submodule (𝓞 K) V} {A : Type} [AddCommGroup A]
  [Module (𝓞 K ⧸ w.asIdeal) A] {g : V → A}
end LinOn
end Frame
section Fibre
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def Deco.ofFrames (N : Submodule (𝓞 E) (Sp E n))
    (β : ∀ P : HeightOneSpectrum (𝓞 E), Sp E n → (Fin n → 𝓞 E ⧸ P.asIdeal))
    (φ : ∀ P : ST, Fin n → 𝓞 E ⧸ P.1.asIdeal) (h : GLG E n SG) : Deco E n ST SG where
  N := N
  f P x := φ P ⬝ᵥ β P.1 x
  be w x := (h w).1.mulVec (β w.1 x)
end Fibre
section Abstract
variable {A H D D₀ : Type} [Group A] [Group H] [MulAction (A × H) D] [MulAction A D₀]
end Abstract
section Mass
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
abbrev UniLat : Type :=
  {N : Submodule (𝓞 E) (Sp E n) // Submodule.IsLattice E N ∧ IsUnimodular (hStd E n) N}
variable {E n}
theorem gmap_unimodular {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ UF E n) {N : Submodule (𝓞 E) (Sp E n)}
    (hN : IsUnimodular (hStd E n) N) : IsUnimodular (hStd E n) (gmap g N) := by
  unfold IsUnimodular at *
  rw [dual_gmap g hg, hN]
instance : MulAction (UF E n) (UniLat E n) where
  smul g N := ⟨gmap g.1 N.1, gmap_lattice g.1 N.1 N.2.1, gmap_unimodular g.2 N.2.2⟩
  one_smul N := Subtype.ext (Submodule.map_id N.1)
  mul_smul a b N := Subtype.ext (by
    change N.1.map _ = (N.1.map _).map _
    rw [← Submodule.map_comp]
    rfl)
variable (E n)
abbrev UniCl : Type := MulAction.orbitRel.Quotient (UF E n) (UniLat E n)
abbrev autU (N : UniLat E n) : Subgroup (UF E n) := MulAction.stabilizer (UF E n) N
def massC : ℝ := ∑ᶠ c : UniCl E n, ((Nat.card (autU E n (Quotient.out c)) : ℕ) : ℝ)⁻¹
variable {E n}
def UniLat.std (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) : UniLat E n :=
  ⟨stdLat E n, stdLat_lattice, stdLat_unimodular⟩
end Mass
section MassGenus
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end MassGenus
section Count
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def DecoSet.lat (d : DecoSet E n ST SG) : UniLat E n := ⟨d.1.N, d.2.lat, d.2.uni⟩
variable (E n ST SG) in

def decoCard : ℕ :=
  (∏ P : ST, (Nat.card (𝓞 E ⧸ P.1.asIdeal) ^ n - 1)) * ∏ w : SG, Nat.card (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal))
end Count
section Idx
variable {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
  (Λ : LevFam E K n SG)
def LevFam.idx : ℕ := ∏ w : SG, (Λ w).H.index
end Idx
section FormCount
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end FormCount
section IdxQ
def idxQ (q n e : ℕ) : ℕ := (∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) / q ^ e
end IdxQ
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (X R) in

def massk : ℝ := massC X.E (R.N 0)
def IpiC (Ch : Chars X Pr R.m) : ℕ := (colLev Ch 0).idx
variable (Pr R) in

def IsigC : ℕ := ∏ w : Pr.vGs, (HPsym (𝓞 X.E ⧸ w.1.asIdeal) R.r R.k R.rS).index
variable (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def dimC (u : Pr.Word) (τ : X.Tau) : ℕ := Nat.card (Formalism.GradedWeylDivisibility.ssIdx (R.N 0) (R.N 0) (W.lamTrue u 0 τ).natW)
def dstarC (u : Pr.Word) : ℝ := massk X R * (IpiC Ch : ℝ) * ∏ τ, (dimC W u τ : ℝ)
end Cols
section Inst
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def hcSeq (u : Pr.Word) (τ : X.Tau) : ℕ → ℝ := fun i => if h : i < R.k then (((W.hc u τ).u ⟨i, h⟩ : ℚ) : ℝ) else 0
def enumSeq {α : Type} [Zero α] (e : X.Tau ≃ Fin X.f) (F : X.Tau → α) : ℕ → α :=
  fun ρ => if h : ρ < X.f then F (e.symm ⟨ρ, h⟩) else 0
end Inst
section Rows
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (X R) in

def massr : ℝ := massC X.E R.r
variable (Pr R) in

def DstarC (dsig : X.Tau → ℝ) : ℝ := massr X R * (IsigC Pr R : ℝ) * ∏ τ, dsig τ
variable (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def XuC (dsig : X.Tau → ℝ) (u : Pr.Word) : ℝ :=
  (DstarC Pr R dsig / dstarC W Ch u) ^ ((1 : ℝ) / ((X.f : ℝ) * R.k))
def InWindow (dsig : X.Tau → ℝ) (Γ : ℝ) (u : Pr.Word) : Prop :=
  XuC W Ch dsig u * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) ≤ Pr.T u ∧
    (Pr.T u : ℝ) ≤ XuC W Ch dsig u * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) * (1 + 1 / ((X.f : ℝ) * R.k))
end Rows
section WeylTest
open Finset Formalism.LogVandermondeBounds.StandardLattice Formalism.GradedWeylDivisibility
end WeylTest
section Unram
end Unram
section Weighted
variable {A H D D₀ : Type} [Group A] [Group H] [MulAction (A × H) D] [MulAction A D₀]
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Weighted
section Whole
end Whole
end Formalism.L2.Col


