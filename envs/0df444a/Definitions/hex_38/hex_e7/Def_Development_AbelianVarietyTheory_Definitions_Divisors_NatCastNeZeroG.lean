-- Prove2me | Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:59:02.725708+00:00
-- url     : https://prove2.me/theorems/38e762ca-51ef-513e-89a5-eb54228802b3
-- title:
--   Nat Cast Ne Zero G
-- statement:
--   Definitions and structural lemmas for Nat Cast Ne Zero G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NatCastNeZeroG.lean

import Mathlib
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad
namespace GlobalTheory.ConstLat
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def RelFlag {C : CxSt F} {N : ℕ} (A A' : Fin N → Adl C Y) (p n k : ℕ) : Prop :=
  n ≠ 0 ∧ ∃ (V : Cover Y) (W : Y.X.Opens) (ι : Type) (U : ι → V.X.Opens) (M M' : ι → Matrix (Fin N) (Fin N) V.X.functionField)
    (c c' : ι → Fin N → V.G.functionFieldˣ) (P Q : Matrix (Fin N) (Fin N) V.X.functionField), genericPoint Y.X ∈ W ∧
    P * Q = 1 ∧ (∀ i j, IsIntegral ℤ ((n : V.X.functionField) * P i j) ∧ IsIntegral ℤ ((n : V.X.functionField) * Q i j)) ∧
    (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ a, ∀ x ∈ U a, ¬ IsUnit (p : V.X.presheaf.stalk x) →
      (∀ i j, RegAt x (M a i j) ∧ RegAt x (M' a i j) ∧ RegAt x ((n : V.X.functionField) * P i j)) ∧
        UnitAt x (M a).det ∧ UnitAt x (M' a).det) ∧
    (∀ a i (z : V.G), V.j z ∈ U a →
      UnitAt z (V.φ (genAt (A i).D (V.π z)) * c a i) ∧ UnitAt z (V.φ (genAt (A' i).D (V.π z)) * c' a i)) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W →
      ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
      ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
        (∀ i, (A i).lg v e y =
            Real.log (e.w (valAt z (V.φ (genAt (A i).D (below y.1)) * (c a i : V.G.functionField)))) ∧
          (A' i).lg v e y =
            Real.log (e.w (valAt z (V.φ (genAt (A' i).D (below y.1)) * (c' a i : V.G.functionField))))) ∧
        ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ i,
          (∀ j, j < i → e.w (valAt (z ≫ V.j) (((M' a)⁻¹ * P * M b) i j)) ≤ e.w (p : AlgebraicClosure F) ^ k) ∧
          e.w (valAt (z ≫ V.j) (((M' a)⁻¹ * P * M b) i i) -
            valAt z ((c' a i / c b i : V.G.functionFieldˣ) : V.G.functionField)) ≤ e.w (p : AlgebraicClosure F) ^ k
namespace RelEx
def scaled (C : CxSt F) (Y : Var F) (m : ℕ) : Adl C Y :=
  { Adl.triv C Y with lg := fun v e y => (Adl.triv C Y).lg v e y + Real.log (e.w m) }
end RelEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
def eigAt (a : ℕ → Bool) (R : Option ℝ) (s : ℤ) (k : ℕ) : Sym E →₀ ℤ :=
  match (letters Dw)[k]? with
  | some z => Finsupp.single (a, R, .inl (z.1, (z.2 : ℕ))) s
  | none => 0
def eigSym (a : ℕ → Bool) (R : Option ℝ) {g : ℕ} : Fin g ⊕ Fin g → (Sym E →₀ ℤ)
  | .inl k => eigAt Dw a R 1 k
  | .inr k => eigAt Dw a R (-1) (Fin.rev k)
end GlobalTheory.ConstLat
end


