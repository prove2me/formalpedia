-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.exists_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:57.702+00:00
-- url     : https://prove2.me/submissions/0c29f668-1502-495f-98c1-d3ea88d7335f

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Theorems.hex_2e.hex_5b.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_fix_left
import Theorems.hex_45.hex_3a.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_frame_embedding_projection
import Theorems.hex_f7.hex_d1.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_projection_frame_embedding
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_unitary_of_frame_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Formalism.UG Sa2 Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {c : S →+* S} {J : Matrix m m S} {K : Matrix n n S} {a : S} {V : Matrix m n S} {P : Matrix n m S}
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (h : IsFrame c J K a V P) {b : S} (hab : b * a = 1) {L : Matrix m m S}
    (hL : L * J = 1) (g : UJ c J) (hq : (g.1 : Matrix m m S) * (1 - V * P) = 1 - V * P) :
    ∃ y : UJ c K, uHom h y = g ∧ (y.1 : Matrix n n S) = P * (g.1 : Matrix m m S) * V := by
  set G : Matrix m m S := (g.1 : Matrix m m S) with hG
  set H : Matrix m m S := ((g⁻¹).1 : Matrix m m S) with hH
  have hHG : H * G = 1 := by
    have e : ((g⁻¹ * g).1 : GL m S) = 1 := by rw [inv_mul_cancel]; rfl
    exact congrArg Units.val e
  have hGH : G * H = 1 := by
    have e : ((g * g⁻¹).1 : GL m S) = 1 := by rw [mul_inv_cancel]; rfl
    exact congrArg Units.val e
  have h1 : (1 - V * P) * G = 1 - V * P := fix_left h hL g.2 hq
  have hq' : H * (1 - V * P) = 1 - V * P := by
    calc H * (1 - V * P) = H * (G * (1 - V * P)) := by rw [hq]
      _ = 1 - V * P := by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  have h1' : (1 - V * P) * H = 1 - V * P := by
    calc (1 - V * P) * H = (1 - V * P) * G * H := by rw [h1]
      _ = 1 - V * P := by rw [Matrix.mul_assoc, hGH, Matrix.mul_one]
  have eG : emb0 V P (P * G * V) = G := frame_embedding_projection h.pv hq h1
  have eH : emb0 V P (P * H * V) = H := frame_embedding_projection h.pv hq' h1'
  have hxy : (P * G * V) * (P * H * V) = 1 := by
    have := projection_frame_embedding h.pv ((P * G * V) * (P * H * V))
    rw [embed_mul h.pv, eG, eH, hGH, Matrix.mul_one, h.pv] at this
    exact this.symm
  have hyx : (P * H * V) * (P * G * V) = 1 := by
    have := projection_frame_embedding h.pv ((P * H * V) * (P * G * V))
    rw [embed_mul h.pv, eG, eH, hHG, Matrix.mul_one, h.pv] at this
    exact this.symm
  let x : GL n S := ⟨P * G * V, P * H * V, hxy, hyx⟩
  have hb : IsFrame c J K a V P := h
  have hu : cT c (x : Matrix n n S) * K * (x : Matrix n n S) = K := by
    refine unitary_of_frame_embedding h hab ?_
    change cT c (emb0 V P (P * G * V)) * J * emb0 V P (P * G * V) = J
    rw [eG]
    exact g.2
  refine ⟨⟨x, hu⟩, Subtype.ext (Units.ext eG), rfl⟩
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
