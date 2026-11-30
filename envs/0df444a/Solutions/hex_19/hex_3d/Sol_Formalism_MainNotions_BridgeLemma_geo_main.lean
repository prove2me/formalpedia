-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:50.915285+00:00
-- url     : https://prove2.me/submissions/d8194124-1a47-4177-abcb-22f158405cc3

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_8d.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_geo_Y_v
import Theorems.hex_e1.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_geo_skew
import Theorems.hex_c4.hex_ba.Thm_Formalism_MainNotions_BridgeLemma_geo_side
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c2.hex_45.Thm_Formalism_MainNotions_BridgeLemma_geometric_decomposition_maps_perp_into_flag
import Theorems.hex_e9.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_geo_hw
import Theorems.hex_0a.hex_73.Thm_Formalism_MainNotions_BridgeLemma_geo_hsk
import Theorems.hex_2e.hex_88.Thm_Formalism_MainNotions_BridgeLemma_geo_Z_det
import Theorems.hex_cb.hex_35.Thm_Formalism_MainNotions_BridgeLemma_geo_gram_unit
import Theorems.hex_f0.hex_80.Thm_Formalism_MainNotions_BridgeLemma_geo_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (K : Type) [Field K] [Algebra K E] (F : FlagG S r T) (F' : FlagG S r T')
    (han : ∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X)
    (han' : ∀ y : S.V, (∀ a, S.hT (F'.fvec a) y = 0) → S.hT y y = 0 → y ∈ F'.X)
    (hrel : Relevant K F F') (hj : j ≤ r + 1)
    (hcase : (j ≤ r ∧ Dl F F' j ≠ 0) ∨ (j = r + 1 ∧ Gflag F F' ≠ 0)) (A A' : Matrix (Fin j) (Fin j) E)
    (hA : StrictUp A) (hA' : StrictUp A')
    (hR : Aᴴ * (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) +
      (Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj) * A' = 0) :
    Algebra.trace K E (supSum A) = Algebra.trace K E (supSum A') := by
  have hu := geo_gram_unit F F' hj hcase
  set Y := geoY (geoV F F' hj) (geoW F F' hj A A') with hY
  have H1 : Y ∈ LieU S := fun x y =>
    geo_skew _ _ hu (geo_hw F F' hj A A') (geo_hsk F F' hj A A' hA hA' hR) x y
  have H2 : ∀ a : Fin j, Y (F.fvec (Fin.castLE hj a)) = geoImg F hj A a := fun a =>
    geo_Y_v (geoV F F' hj) (geoW F F' hj A A') hu (Sum.inl a)
  have H2' : ∀ a : Fin j, Y (F'.fvec (Fin.castLE hj a)) = geoImg F' hj A' a := fun a =>
    geo_Y_v (geoV F F' hj) (geoW F F' hj A A') hu (Sum.inr a)
  have hdec := geo_dec F F' hj A A' hu
  have c1 : (j ≤ r ∧ (Matrix.of fun a c : Fin j =>
        S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c))).det ≠ 0) ∨
      (j = r + 1 ∧ ∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X) := by
    rcases hcase with ⟨h, hD⟩ | ⟨h, _⟩
    · exact Or.inl ⟨h, geo_Z_det F F' hj hD⟩
    · exact Or.inr ⟨h, han⟩
  have c2 : (j ≤ r ∧ (Matrix.of fun a c : Fin j =>
        S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c))).det ≠ 0) ∨
      (j = r + 1 ∧ ∀ y : S.V, (∀ a, S.hT (F'.fvec a) y = 0) → S.hT y y = 0 → y ∈ F'.X) := by
    rcases hcase with ⟨h, hD⟩ | ⟨h, _⟩
    · refine Or.inl ⟨h, ?_⟩
      have e : (Matrix.of fun a c : Fin j => S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c))) =
          ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ := by
        ext a c
        show S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) = star (S.hT (F.fvec _) (F'.fvec _))
        rw [← S.herm.eq]; rfl
      rw [e, Matrix.det_conjTranspose]
      exact star_ne_zero.2 (geo_Z_det F F' hj hD)
    · exact Or.inr ⟨h, han'⟩
  have s1 := geo_side hj F A hA Y H1 H2 (geometric_decomposition_maps_perp_into_flag F F' hj A A' hA hA' Y hdec H1 H2 c1)
  have s2 := geo_side hj F' A' hA' Y H1 H2' (geometric_decomposition_maps_perp_into_flag F' F hj A' A hA' hA Y hdec.symm H1 H2' c2)
  have := hrel Y ⟨s1.1, s2.1⟩
  unfold FlagG.dpsi at this
  rwa [s1.2, s2.2] at this
end Formalism.MainNotions.BridgeLemma
