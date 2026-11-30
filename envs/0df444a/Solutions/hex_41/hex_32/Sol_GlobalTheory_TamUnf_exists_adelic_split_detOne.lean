-- Prove2me | solution 1 for GlobalTheory.TamUnf.exists_adelic_split_detOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:17:11.230126+00:00
-- url     : https://prove2.me/submissions/0af9a142-daad-4857-8620-30ce261a32ea

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplitting
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_AdSplit_exists_adele_equiv
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_Mem_VolSplit_exists_adelic_split
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic
import Theorems.hex_63.hex_f8.Thm_GlobalTheory_TamUnf_mem_finSU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.TamUnf
namespace GlobalTheory.TamUnf
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ)
    (J : Matrix (Fin M) (Fin M) E),
    ∃ e : SUAdelic σ J ≃ₜ*
        ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ J).subtype).ker : Subgroup (HA (Ainf F) σ J)) ×
          finSU σ J,
      ∀ h, ((HA.mat (Ainf F) σ J (e h).1.1 : GL (Fin M) (Ainf F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Ainf F ⊗[F] E)) =
          ((HA.mat (AF F) σ J h.1 : GL (Fin M) (AF F ⊗[F] E)) : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)).map
            (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) ∧
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J (e h).2.1 : GL (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)) =
          finMat σ J h.1 := by
  intro F E _ _ _ _ _ σ M J
  obtain ⟨e0, he0⟩ := GlobalTheory.Mem.VolSplit.exists_adelic_split F E σ M J
  obtain ⟨e, he, -, -⟩ := GlobalTheory.AdSplit.exists_adele_equiv F E
  let pInf : AF F ⊗[F] E →+* Ainf F ⊗[F] E := (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)).toRingHom
  let pFin : AF F ⊗[F] E →+* Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E :=
    (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)).toRingHom
  have hinf : ∀ k : HA (Ainf F) σ J,
      k ∈ ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ J).subtype).ker : Subgroup (HA (Ainf F) σ J)) ↔
      ((HA.mat (Ainf F) σ J k : GL (Fin M) (Ainf F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Ainf F ⊗[F] E)).det = 1 :=
    fun k => by
      show Matrix.GeneralLinearGroup.det ((HR (Ainf F) σ J).subtype k) = 1 ↔ _
      rw [Units.ext_iff]
      rfl
  have key : ∀ g, g ∈ SUAdelic σ J ↔
      (e0 g).1 ∈ ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ J).subtype).ker : Subgroup (HA (Ainf F) σ J)) ∧
        (e0 g).2 ∈ finSU σ J := fun g => by
    rw [hinf, mem_finSU, (he0 g).1, (he0 g).2, GlobalTheory.Published.StrongApprox.mem_SUAdelic]
    have h1 := pInf.map_det (HA.mat (AF F) σ J g).1
    have h2 := pFin.map_det (HA.mat (AF F) σ J g).1
    constructor
    · intro hg
      have hg' : (HA.mat (AF F) σ J g).1.det = 1 := hg
      rw [hg', map_one] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨a, b⟩
      show (HA.mat (AF F) σ J g).1.det = 1
      refine e.injective (Prod.ext ?_ ?_)
      · rw [(he _).1, (he _).1]
        exact (h1.trans a).trans (map_one pInf).symm
      · rw [(he _).2, (he _).2]
        exact (h2.trans b).trans (map_one pFin).symm
  exact ⟨restrictProd e0 _ _ _ key, fun h => ⟨(he0 h.1).2, (he0 h.1).1⟩⟩
end GlobalTheory.TamUnf
