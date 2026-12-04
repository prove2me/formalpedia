-- Prove2me | Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:29:31.710764+00:00
-- url     : https://prove2.me/theorems/335e034c-7acb-5438-b9e4-de3aa6fbee9a
-- title:
--   Right Translate Operator Mul Local Operator Has Sum
-- statement:
--   Definitions and structural lemmas for Right Translate Operator Mul Local Operator Has Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightTranslateOperatorMulLocalOperatorHasSum.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_RawLift_Model_trivAt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
namespace GlobalTheory.RawLift.Eu
section Local
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem unitaryAdeleMatrix_mul (V : HSp D) (g h : GA D V) : Formalism.L2.Theta.mt V (g * h) = Formalism.L2.Theta.mt V g * Formalism.L2.Theta.mt V h := by
  unfold Formalism.L2.Theta.mt
  rw [map_mul]; rfl
theorem supportedAtIdempotent_iff_smul_matrix_sub_one (V : HSp D) (f : AE D) (g : GA D V) :
    SuppF V f g ↔ f • (Formalism.L2.Theta.mt V g - 1) = Formalism.L2.Theta.mt V g - 1 := by
  constructor
  · intro h; ext a b; rw [Matrix.smul_apply, smul_eq_mul]; exact h a b
  · intro h a b; have := congrFun (congrFun h a) b; rw [Matrix.smul_apply, smul_eq_mul] at this; exact this
theorem supportedAtAdeleIdempotent_mul_closed (V : HSp D) (f : AE D) {g h : GA D V} (hg : SuppF V f g) (hh : SuppF V f h) :
    SuppF V f (g * h) := by
  rw [supportedAtIdempotent_iff_smul_matrix_sub_one] at *
  have e : Formalism.L2.Theta.mt V (g * h) - 1 = (Formalism.L2.Theta.mt V g - 1) * (Formalism.L2.Theta.mt V h - 1) +
      (Formalism.L2.Theta.mt V g - 1) + (Formalism.L2.Theta.mt V h - 1) := by
    rw [unitaryAdeleMatrix_mul]; noncomm_ring
  rw [e, smul_add, smul_add, ← Matrix.smul_mul, hg, hh]
theorem supportedAtAdeleIdempotent_inv_closed (V : HSp D) (f : AE D) {g : GA D V} (hg : SuppF V f g) : SuppF V f g⁻¹ := by
  rw [supportedAtIdempotent_iff_smul_matrix_sub_one] at *
  have hm : Formalism.L2.Theta.mt V g⁻¹ * Formalism.L2.Theta.mt V g = 1 := by rw [← unitaryAdeleMatrix_mul, inv_mul_cancel]; rfl
  have e : Formalism.L2.Theta.mt V g⁻¹ - 1 = -(Formalism.L2.Theta.mt V g⁻¹ * (Formalism.L2.Theta.mt V g - 1)) := by
    rw [Matrix.mul_sub, hm]; noncomm_ring
  rw [e, smul_neg, ← Matrix.mul_smul, hg]
def mkLX (R : RealDat D A Ks) (i : Fin D.R.m) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D (Wc D i))
    (hg : g ∈ locSet R i v) : LX R i v :=
  Quotient.mk _ ⟨g, hg⟩
theorem levelCosetRepresentative_mem_supportedSet {R : RealDat D A Ks} {i : Fin D.R.m} {v : HeightOneSpectrum (𝓞 D.host.F)} (x : LX R i v) :
    rep x ∈ locSet R i v := (Quotient.out x).2
def dcSetoid (R : RealDat D A Ks) (i : Fin D.R.m) (v : HeightOneSpectrum (𝓞 D.host.F)) : Setoid (LX R i v) where
  r x y := ∃ k₁ ∈ {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k}, ∃ k₂ ∈ {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k},
    rep y = k₁ * rep x * k₂
  iseqv := by
    refine ⟨fun x => ⟨1, ⟨(levW R i).one_mem, (Model.trivAt_one _ _).2⟩, 1, ⟨(levW R i).one_mem, (Model.trivAt_one _ _).2⟩,
      by group⟩, ?_, ?_⟩
    · rintro x y ⟨k₁, ⟨h1l, h1s⟩, k₂, ⟨h2l, h2s⟩, h⟩
      refine ⟨k₁⁻¹, ⟨(levW R i).inv_mem h1l, supportedAtAdeleIdempotent_inv_closed _ _ h1s⟩, k₂⁻¹,
        ⟨(levW R i).inv_mem h2l, supportedAtAdeleIdempotent_inv_closed _ _ h2s⟩, ?_⟩
      rw [h]; group
    · rintro x y z ⟨k₁, ⟨h1l, h1s⟩, k₂, ⟨h2l, h2s⟩, h⟩ ⟨l₁, ⟨g1l, g1s⟩, l₂, ⟨g2l, g2s⟩, h'⟩
      refine ⟨l₁ * k₁, ⟨mul_mem g1l h1l, supportedAtAdeleIdempotent_mul_closed _ _ g1s h1s⟩, k₂ * l₂,
        ⟨mul_mem h2l g2l, supportedAtAdeleIdempotent_mul_closed _ _ h2s g2s⟩, ?_⟩
      rw [h', h]; group
def dcMap {R : RealDat D A Ks} {i : Fin D.R.m} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (C : Quotient (dcSetoid R i v) → Finset (GA D (Wc D i)))
    (hCs : ∀ b, ∀ δ ∈ C b, SuppF (Wc D i) (fid D v) δ)
    (hC : ∀ b, IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k} (rep (Quotient.out b)) (C b))
    (p : Σ b, ↥(C b)) : LX R i v :=
  mkLX R i v p.2.1 ⟨((hC p.1).1 p.2.1 p.2.2).1, hCs p.1 p.2.1 p.2.2⟩
end Local
end GlobalTheory.RawLift.Eu
end


