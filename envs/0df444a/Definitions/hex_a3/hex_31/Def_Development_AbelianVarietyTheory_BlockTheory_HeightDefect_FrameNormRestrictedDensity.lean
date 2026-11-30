-- Prove2me | Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:49:06.674137+00:00
-- url     : https://prove2.me/theorems/a331a05b-69d6-5ad5-be03-9edb7f5ce18e
-- title:
--   Frame Norm Restricted Density
-- statement:
--   Definitions and structural lemmas for Frame Norm Restricted Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FrameNormRestrictedDensity.lean

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Core D}
abbrev FrameNorms (T : Core D) (j : ℕ) : Type :=
  ∀ σ : T.Q.c.F →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt σ) → Ix (T.Q.Dw j) → ℝ
abbrev GenericFrames (T : Core D) (j : ℕ) : Type :=
  ∀ Z : Comp (T.Q.Xo j) T.Q.c, ∀ P : Om Z →+* ℂ, FrPt (T.Q.Xo j) T.Q.c (CAt (sgOf P))
def ProdInLattice (h : LawsCore T) (j : ℕ) (wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j) (n : ℕ) : Prop :=
  ∀ s : Fin n → Fin (N + 1), ∃ F : (recB h).Cusp j (WeightAlgebra.wsmul n wL),
    F ∈ (recB h).Mlat j (WeightAlgebra.wsmul n wL) ∧ F.1 = ∏ k, w (s k)
def genNorm {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
    (ka : WeightFamilies.Wt D j) (f : T.R j) (Z : Comp (T.Q.Xo j) T.Q.c) (P : Om Z →+* ℂ) : ℝ :=
  nrmC fn (yP Z) (wtZ (wtA ka) ka.n) (valC hG (wtA ka) ka.n f Z) P
def genSup {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j)
    (ka : WeightFamilies.Wt D j) (f : T.R j) (Z : Comp (T.Q.Xo j) T.Q.c) (σ : T.Q.c.F →+* ℂ) : ℝ :=
  ⨆ P : ReciprocityTheory.ChartRestriction.G.T0.PT (Ω := Om Z) σ, genNorm hG fn yP ka f Z P
def IsRestr {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c) (Z : Comp (T.Q.Xo j) T.Q.c) (f f' : T.R j) : Prop :=
  evC hG Z f' = evC hG Z f ∧ ∀ Z' : Comp (T.Q.Xo j) T.Q.c, Z' ≠ Z → evC hG Z' f' = 0
def RestrDensity (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (ka : WeightFamilies.Wt D j) : Prop :=
  ∀ F : (recB h).Cusp j ka, F ∈ (recB h).Mlat j ka → ∀ Z : Comp (T.Q.Xo j) T.Q.c, evC hG Z F.1 ≠ 0 →
    ∃ F' : (recB h).Cusp j ka, F' ∈ (recB h).Mlat j ka ∧ IsRestr hG Z F.1 F'.1 ∧
      ∀ σ : T.Q.c.F →+* ℂ, (recB h).supN j ka σ F' ≤ genSup hG fn yP ka F.1 Z σ
def ConstBound (large₂ : SizeData₂ D) {j : ℕ} (ka : WeightFamilies.Wt D j) (C A P : ℝ) (n : ℕ) (wL : WeightFamilies.Wt D j) : Prop :=
  WeightFamilies.PP0v D large₂ C A * (1 + Real.log ka.size) * ka.size ≤ P * n * wL.size
def LamInputs (h : LawsCore T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (large₂ : SizeData₂ D) (C A P : ℝ) (wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j)
    (n : ℕ) : Prop :=
  ProdInLattice h j wL w n ∧ RestrDensity h j hG fn yP (WeightAlgebra.wsmul n wL) ∧
    ConstBound large₂ (WeightAlgebra.wsmul n wL) C A P n wL
def IsFrameNorm (T : Core D) (j : ℕ) (fn : FrameNorms T j) : Prop :=
  ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ →
    (∀ (t : Ix (T.Q.Dw j) → (CAt σ)ˣ) (y y' : FrPt (T.Q.Xo j) T.Q.c (CAt σ)), FrBor t y y' →
      ∀ i, |fn σ y' i| = cabs ((t i : (CAt σ)ˣ) : CAt σ) * |fn σ y i|) ∧
    ∀ (k : (T.U j σ).Comp) (x : ((T.U j σ).X k).dom),
      (∀ τ i, ‖ReciprocityTheory.ChartRestriction.G.FD.dmin ((T.U j σ).X k).Gm x.1 τ i‖ = 1) →
        |fn σ ((T.U j σ).un k x) none| = 1 ∧
          ∀ u, |fn σ ((T.U j σ).un k x) (some u)| = Real.sqrt (2 * Real.pi * xiR D)
def FrameNormsMatchGenericFrames {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j) : Prop :=
  (∀ Z, CBase hG Z (yP Z)) ∧ IsFrameNorm T j fn ∧ FnConj (T.Q.Xo j) T.Q.c fn yP
def LamInputsClaim : Prop :=
  ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ), InR D j →
    ∀ (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j) (yP : GenericFrames T j), FrameNormsMatchGenericFrames hG fn yP →
    ∀ (large₂ : SizeData₂ D) (C A P : ℝ) (wL : WeightFamilies.Wt D j) (N : ℕ) (w : Fin (N + 1) → (recB h).Cusp j wL) (n : ℕ),
      (∀ k, w k ∈ (recB h).Mlat j wL) → 1 ≤ n → 0 ≤ WeightFamilies.PP0v D large₂ C A →
      WeightFamilies.PP0v D large₂ C A * (1 + Real.log (n * wL.size)) ≤ P →
      LamInputs h j hG fn yP large₂ C A P wL (fun k => (w k).1) n
end GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity


