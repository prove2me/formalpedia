-- Prove2me | solution 1 for HeightCancellation.G.grNorm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:42.740796+00:00
-- url     : https://prove2.me/submissions/8dd26890-93a4-46a1-baa5-e2e30ff8fcec

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Theorems.hex_af.hex_a4.Thm_HeightCancellation_G_step_eq
import Theorems.hex_88.hex_8d.Thm_HeightCancellation_G_sub_mem_step
import Theorems.hex_9e.hex_41.Thm_HeightCancellation_G_frame_change
import Theorems.hex_8c.hex_e6.Thm_HeightCancellation_G_gram_change
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_01.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_frame_change
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω Ω' : Type} [Field Ω] [Field Ω']
  {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
  {x : (Σ k, J k) → Ω} {x' : (Σ k, J' k) → Ω'}
namespace HeightCancellation.G
theorem _root_.solution (A : HodgeCpt Y S x) {z : Spec (CommRingCat.of ℂ) ⟶ A.X} {r : ℕ} {L : Lat A.ξ A.Li}
    {b b₀ : Fin r → A.Li} (hb : L.IsFrameAt b ⟨centre z, A.all _⟩) {Γ : Matrix (Fin r) (Fin r) ℂ}
    (hG : A.M.GramAt A.t.PP.L z b Γ) (hP : Γ.PosDef) {Q U : Matrix (Fin r) (Fin r) Ω} (hQ : b₀ = colFrame b Q)
    (hU : U.BlockTriangular id) (dU : U.det ≠ 0) {h : Matrix (Fin r) (Fin r) ℂ} (hd : h.det ≠ 0)
    (hv : ∀ p q, ValAt A.ξ z ((Q * U) p q) (h p q)) (k : Fin r) :
    A.M.IsGrNorm A.t.PP.L L b₀ k z (U k k) (grN (hᴴ * Γ * h) k) := by
  have e : colFrame b (Q * U) = colFrame b₀ U := by rw [colFrame_mul, ← hQ]
  refine ⟨A.all _, colFrame b₀ U, hᴴ * Γ * h, step_eq hU dU, e ▸ frame_change _ hb hv hd, sub_mem_step hU k,
    e ▸ gram_change A hG hv, hP.conjTranspose_mul_mul_same ?_, rfl⟩
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det h).2 hd.isUnit)
end HeightCancellation.G
