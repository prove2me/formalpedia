-- Prove2me | solution 1 for GlobalTheory.CentProd.charpoly_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:00.186745+00:00
-- url     : https://prove2.me/submissions/16351e17-1b3d-49e6-b278-4a717db6db20

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionEmbeddingBaseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
open GlobalTheory GlobalTheory.CentProd
open GlobalTheory.LKRes
namespace GlobalTheory.CentProd
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (N : GL (Fin n) R) (i : Fin (d + 1)) :
    (glPiEquiv d n e N i).val.charpoly = N.val.charpoly.map ((Pi.evalRingHom (fun _ => S) i).comp (e : R →+* _)) := by
  have h : (glPiEquiv d n e N i).val = ((Pi.evalRingHom (fun _ => S) i).comp (e : R →+* _)).mapMatrix N.val := by
    ext a b
    rfl
  rw [h, RingHom.mapMatrix_apply, Matrix.charpoly_map]
end GlobalTheory.CentProd
