-- Prove2me | solution 1 for Formalism.L2.DIV.lattice_unimodular_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:51:55.586406+00:00
-- url     : https://prove2.me/submissions/df4c6595-e6bc-4e08-a4bd-e8f19cd5399c

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_7a.hex_16.Thm_Formalism_L2_DIV_hat_selfdual
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d8.hex_c4.Thm_Formalism_UG_P_csDual_span
import Theorems.hex_3e.hex_ac.Thm_Formalism_UG_P_csGlob_int
import Theorems.hex_eb.hex_36.Thm_Formalism_UG_P_csScale_glob
import Theorems.hex_2f.hex_ea.Thm_Formalism_UG_P_csSpan_back
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
namespace Formalism.L2.DIV
theorem _root_.solution : LatAtUnimod := by
  intro F E _ _ _ _ _ _ hc n J L K hL c
  have hfin : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 hL.lat.fg
  have hspan := hL.lat.span_eq_top
  set y : GL (Fin n) (E ⊗[F] Af F) := ((rep c : UA hc J) : GL (Fin n) (E ⊗[F] Af F)) with hy
  have hyU : y ∈ UPts hc.sig J (Af F) := (rep c : UA hc J).2
  have hint : ∀ x ∈ L, ∀ z ∈ L, IsIntegral ℤ (((1 : ℤ) : E) * hform (hc.sig : E →+* E) J x z) := by
    intro x hx z hz
    have hz' : z ∈ dualSet (hc.sig : E →+* E) J L := by rw [hL.selfdual]; exact hz
    obtain ⟨a, ha⟩ := hz' x hx
    rw [Int.cast_one, one_mul, ← ha]
    exact RingOfIntegers.isIntegral_coe a
  refine ⟨hL.herm, hL.unit, hL.tdef, Formalism.UG.P.global_lattice_isLattice_holds F E (Fin n) L hfin hspan y, ?_⟩
  ext z
  constructor
  · intro hz
    show ((y⁻¹ : GL (Fin n) (E ⊗[F] Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *ᵥ
      (fun i => inclE (F := F) (Af F) (z i)) ∈ latS (F := F) (Af F) (intAf F E) L
    refine hat_selfdual hc.sig J L hspan hL.selfdual _ fun l hl => ?_
    have hg' : cT (sigR hc.sig (Af F)) (y : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *
        J.map (inclE (F := F) (Af F)) * (y : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) =
        J.map (inclE (F := F) (Af F)) := hyU
    have h3 := Formalism.UG.P.hform_mulVec (sigR hc.sig (Af F)) (J.map (inclE (F := F) (Af F)))
      (y : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) (fun i => inclE (F := F) (Af F) (l i))
      (((y⁻¹ : GL (Fin n) (E ⊗[F] Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) *ᵥ
        (fun i => inclE (F := F) (Af F) (z i)))
    rw [hg', Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h3
    rw [← h3]
    refine Formalism.UG.P.csDual_span hc.sig J (latAt L c) z hz _ ?_
    refine Formalism.UG.P.csSpan_back Formalism.UG.P.integral_adele_approximation_holds L hfin hspan y _ ?_
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    exact Submodule.subset_span ⟨l, hl, rfl⟩
  · intro hz x hx
    have h1 := Formalism.UG.P.csScale_glob hc.sig J L 1 hint y hyU hx hz
    have h2 := Formalism.UG.P.csGlob_int (F := F) _ h1
    rw [Int.cast_one, one_mul] at h2
    exact ⟨⟨_, h2⟩, rfl⟩
end Formalism.L2.DIV
