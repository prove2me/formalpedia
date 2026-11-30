-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.isTransfer_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:16:25.846205+00:00
-- url     : https://prove2.me/submissions/2911beba-e2ae-4ad1-8754-f0fae0cc651a

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
import Theorems.hex_f4.hex_94.Thm_GlobalTheory_EtC_Tr_secMap_sum
import Theorems.hex_a6.hex_9a.Thm_GlobalTheory_EtC_CupSpec_freeGen_map
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_EtC_CupSpec_free_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {Z X : Scheme.{0}} {f : Z ⟶ X} {t : freeSch R X ⟶ freeSch R Z} (ht : IsTransfer R f t)
    (ι : freeSch R Z ⟶ (restr φ).obj (freeSch S Z))
    (hι : ∀ U x, Sec.map ι (freeGen R (yoneda.obj Z) U x) =
      (show Sec ((restr φ).obj (freeSch S Z)) U from freeGen S (yoneda.obj Z) U x))
    (t' : freeSch S X ⟶ freeSch S Z)
    (ht' : ∀ U x, Sec.map t' (freeGen S (yoneda.obj X) U x) =
      (show Sec (freeSch S Z) U from Sec.map ι (Sec.map t (freeGen R (yoneda.obj X) U x)))) :
    IsTransfer S f t' := by
  intro T x m s hs hiso
  apply free_ext
  intro V w
  have e := congrArg (fun g => Sec.map ι (Sec.map g (freeGen R (yoneda.obj T) V w))) (ht T x m s hs hiso)
  change Sec.map ι (Sec.map t (Sec.map ((free R).map (yoneda.map x)) (freeGen R (yoneda.obj T) V w))) =
    Sec.map ι (Sec.map (∑ j, (free R).map (yoneda.map (s j))) (freeGen R (yoneda.obj T) V w)) at e
  change Sec.map t' (Sec.map ((free S).map (yoneda.map x)) (freeGen S (yoneda.obj T) V w)) =
    Sec.map (∑ j, (free S).map (yoneda.map (s j))) (freeGen S (yoneda.obj T) V w)
  rw [freeGen_map, ht']
  rw [freeGen_map] at e
  refine e.trans ?_
  rw [secMap_sum, secMap_sum]
  refine (map_sum (ι.hom.app (op V)).hom _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => ?_)
  change Sec.map ι (Sec.map ((free R).map (yoneda.map (s j))) (freeGen R (yoneda.obj T) V w)) = _
  rw [freeGen_map, freeGen_map, hι]
end GlobalTheory.EtC.Tr
