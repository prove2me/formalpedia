-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.cls_princ_le_iw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:31.426328+00:00
-- url     : https://prove2.me/submissions/79ebdc74-61f2-4129-8d5d-cfa89577f5d1

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_c7.hex_55.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_map
import Theorems.hex_29.hex_13.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_le_congPre
import Theorems.hex_95.hex_4d.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_natCast_mem_max
import Theorems.hex_56.hex_40.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_gp_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
variable (hz : ∃ z : 𝓞 E, z * P.pz = (P.T : 𝓞 E))
  (hint : ∀ x ∈ P.Lb, x ∈ dualSet (P.σ : E →+* E) P.J P.Lb)
  (hdual : ∀ y ∈ dualSet (P.σ : E →+* E) P.J P.Lb, (P.T : E) • y ∈ P.Lb)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (hv : (P.gp i : 𝓞 F) ∈ v.asIdeal)
    (s : SplitAt P.σ v (P.a i)) (g : GL (Fin k) (E ⊗[F] v.adicCompletion F))
    (hg : g ∈ princ (n := Fin k) (intV E v).subtype (Ideal.span {((P.clsD : ℕ) : intV E v)})) :
    bc ((RingHom.fst _ _).comp s.φ.toRingHom) g ∈ iwU F k v := by
  apply cls_princ_le_congPre
  let ψ0 : intV E v →+* v.adicCompletionIntegers F :=
    (((RingHom.fst _ _).comp s.φ.toRingHom).comp (intV E v).subtype).codRestrict (v.adicCompletionIntegers F)
      (fun x => ((s.int x).1 x.2).1)
  refine cls_princ_map (intV E v).subtype _ (algebraMap _ _) _ _ ψ0 (fun x => rfl) ?_ g hg
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  obtain ⟨r, hr⟩ := P.cls_gp_dvd i
  rw [hr, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (cls_natCast_mem_max v _ hv)
end Formalism.MainNotions.Gaps.LG.Par
