-- Prove2me | Definitions.hex_64.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:05.123358+00:00
-- url     : https://prove2.me/theorems/643a17c6-291f-5aa8-9786-cd516af16266
-- title:
--   Frobenius Coeff Support Bdd Below
-- statement:
--   Definitions and structural lemmas for Frobenius Coeff Support Bdd Below, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/FrobeniusCoeffSupportBddBelow.lean

import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_33.hex_ca.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_pow_letter_fa0484abdbde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
open Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
theorem frobeniusCoeff_mem_letter (Lb : LevB W) (T : LocLat G Qp LL O) (c : ZMod n) (ell : ℕ) (y : ↥(W.N T))
    (k : ℤ) :
    ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
      (Lb.levB T (c - (ell : ZMod n)) 1 y k) ∈ DcrisL PD T.ρ (W.emb c) := by
  have h1 := Lb.mem T (c - (ell : ZMod n)) 1 y k
  have h2 := Formalism.MainNotions.UnusedSlot80.ArcF.φVB_pow_letter W T (c - (ell : ZMod n)) h1 ell
  rw [sub_add_cancel, Module.End.pow_apply] at h2
  exact Submodule.smul_mem _ _ h2
def frobeniusCoeff (Lb : LevB W) (T : LocLat G Qp LL O) (c : ZMod n) (ell : ℕ) (y : ↥(W.N T)) (k : ℤ) :
    Dc W T c :=
  ⟨((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
      (Lb.levB T (c - (ell : ZMod n)) 1 y k), frobeniusCoeff_mem_letter Lb T c ell y k⟩
theorem frobeniusCoeff_low_eq_zero (Lb : LevB W) (T : LocLat G Qp LL O) (c : ZMod n) (ell : ℕ) (y : ↥(W.N T))
    (m₀ : ℤ) (hm₀ : ∀ k < m₀, Lb.levB T (c - (ell : ZMod n)) 1 y k = 0) (k : ℤ) (hk : k < m₀) :
    frobeniusCoeff Lb T c ell y k = 0 := by
  apply Subtype.ext
  show ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
      (Lb.levB T (c - (ell : ZMod n)) 1 y k) = 0
  rw [hm₀ k hk, Function.iterate_fixed (map_zero _), smul_zero]
theorem frobeniusCoeff_support_bddBelow (Lb : LevB W) (s : ℕ) (T : LocLat G Qp LL O) (c : ZMod n) (ell : ℕ)
    (y : ↥(W.N T)) :
    BddBelow (Function.support fun k : ℤ => (1 : KsW W s) ⊗ₜ[LL] frobeniusCoeff Lb T c ell y k) := by
  obtain ⟨m₀, hm₀⟩ := Lb.supp T (c - (ell : ZMod n)) 1 y
  refine ⟨m₀, fun k hk => ?_⟩
  by_contra h
  apply hk
  show (1 : KsW W s) ⊗ₜ[LL] frobeniusCoeff Lb T c ell y k = 0
  rw [frobeniusCoeff_low_eq_zero Lb T c ell y m₀ hm₀ k (not_le.1 h), TensorProduct.tmul_zero]
def constLaurentSeries (Lb : LevB W) (s : ℕ) (T : LocLat G Qp LL O) (c : ZMod n) (ell : ℕ) (y : ↥(W.N T)) :
    Amb LL (KsW W s) (Dc W T c) :=
  HahnModule.of (KsW W s) (HahnSeries.ofSuppBddBelow
    (fun k : ℤ => (1 : KsW W s) ⊗ₜ[LL] frobeniusCoeff Lb T c ell y k) (frobeniusCoeff_support_bddBelow Lb s T c ell y))
end Formalism.MainNotions.N.Ln03.Pf


