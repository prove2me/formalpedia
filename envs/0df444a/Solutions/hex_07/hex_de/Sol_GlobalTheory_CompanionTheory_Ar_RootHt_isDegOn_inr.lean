-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.isDegOn_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:17.923829+00:00
-- url     : https://prove2.me/submissions/0d86e8e1-068f-4a42-9e8d-97fc2eea6ea1

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_cd.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_isDegOn_of_tens_neg_one
import Theorems.hex_41.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Flag_gr_gen_of_isFlagVBOn
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
open HodgeCpt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} {𝔐 : HodgeCpt Y S y}
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution (Fl : 𝔐.Flag) {a : CMType H × Fin (D.p + D.q) → K → ℤ} {e : CMType H × Fin (D.p + D.q) → Ω}
    (h : Fl.RootLines a e) (τ : CMType H) (i : Fin D.q) :
    ((𝔐.V (.inr τ)).gr (Fl.b (.inr τ)) i.rev).IsDegOn Set.univ y (-a (τ, Fin.natAdd D.p i)) (e (τ, Fin.natAdd D.p i))⁻¹ := by
  have h₁ := h (τ, Fin.natAdd D.p i)
  have hi : rootIdx D (τ, Fin.natAdd D.p i) = ⟨.inr τ, i.rev⟩ := by
    have h2 := i.2
    simp only [rootIdx, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have hs : rootSgn D (τ, Fin.natAdd D.p i) = -1 := by simp [rootSgn]
  unfold Flag.rootLat at h₁
  rw [hs] at h₁
  generalize rootIdx D (τ, Fin.natAdd D.p i) = q at h₁ hi
  subst hi
  exact isDegOn_of_tens_neg_one (fun p => Flag.gr_gen_of_isFlagVBOn (Fl.sub _) (Set.mem_univ p) _) h₁
end GlobalTheory.CompanionTheory.Ar.RootHt
