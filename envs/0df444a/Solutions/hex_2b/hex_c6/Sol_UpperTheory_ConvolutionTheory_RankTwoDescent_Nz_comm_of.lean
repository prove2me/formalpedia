-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.comm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:05:43.914338+00:00
-- url     : https://prove2.me/submissions/4a120964-ea83-4203-b9cd-2320fd8a00a2

import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Definitions.hex_f6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_TrTranslate
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5e.hex_0c.Thm_UpperTheory_ConvolutionTheory_R2_M_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
open UpperTheory.ConvolutionTheory.RankTwoDescent
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
theorem _root_.solution {h m : GL (Fin 2) (A E)} (hf : FinOne h) (hi : InfOneG m) : m * h = h * m := by
  let f1 : A E →+* InfiniteAdeleRing E := RingHom.fst (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)
  let f2 : A E →+* FiniteAdeleRing (𝓞 E) E := RingHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)
  have hm : f1.mapMatrix m.val = 1 := by
    rw [← map_one f1.mapMatrix]
    exact Matrix.ext fun i j => hi i j
  have hh : f2.mapMatrix h.val = 1 := by
    rw [← map_one f2.mapMatrix]
    exact Matrix.ext fun i j => hf i j
  have e1 : f1.mapMatrix (m * h).val = f1.mapMatrix (h * m).val := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hm, one_mul, mul_one]
  have e2 : f2.mapMatrix (m * h).val = f2.mapMatrix (h * m).val := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hh, one_mul, mul_one]
  exact Units.ext (Matrix.ext fun i j => Prod.ext (congrFun (congrFun e1 i) j) (congrFun (congrFun e2 i) j))
end UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
