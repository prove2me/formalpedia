-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.BwLat.mem_localization_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:52:03.110995+00:00
-- url     : https://prove2.me/submissions/533c9b3e-2375-4766-86b8-39ac63981adc

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_62.hex_87.Thm_GlobalTheory_Mem_Col2_BwLat_isBasisAt_of_isLocBasis
import Theorems.hex_79.hex_53.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_delAtr_fn
import Theorems.hex_ae.hex_67.Thm_GlobalTheory_Mem_Col2_BwLat_localization_LshKer_eq_localization_sup
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Col_Deco_Ok_LshKer_lattice
import Theorems.hex_d4.hex_88.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_ne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Classical
namespace GlobalTheory.Mem.Col2.BwLat
theorem _root_.solution (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K))
    {T : ℕ} (hT : T.Prime) (hST : ∀ P : ST, (T : 𝓞 E) ∈ P.1.asIdeal) (e : ST ≃ ι) (he : ∀ P, bcBelow (emb (e P)) w = P.1)
    {d : Deco E n ST SG} (hd : d.Ok) {a : 𝓞 E} (ha : SepElt ST a) (P : ST) {B B' : GL (Fin n) E}
    (hB : IsLocBasis T (d.Lsh : Set (Fin n → E)) B)
    (hB' : IsLocBasis T ((d.L ⊔ P.1.asIdeal • d.Lsh : Submodule (𝓞 E) (Sp E n)) : Set (Fin n → E)) B')
    (F : Formalism.L2.DIV.VV K lam) :
    F ∈ localization₂ w.asIdeal (delAtr emb lam (d.LshKer P)) ↔ ∃ z ∈ localization₂ w.asIdeal (delStd K lam),
      evV emb 1 lam σ F = fnOf _ (shiftOf lam)
        (fun τ => if τ = e P then atInf (embAt σ emb) ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ
          else atInf (embAt σ emb) ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ) (MvPolynomial.map σ z) := by
  rw [mem_localization_delAtr_fn emb σ lam w (hd.LshKer_lattice ha P) (fun τ => if τ = e P then B' else B)]
  · have e1 : (fun τ => atInf (embAt σ emb) (((if τ = e P then B' else B)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ) =
        fun τ => if τ = e P then atInf (embAt σ emb) ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ
          else atInf (embAt σ emb) ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ := by
      funext τ
      split_ifs <;> rfl
    rw [e1]
  · intro τ
    obtain ⟨Q, rfl⟩ := e.surjective τ
    rw [he]
    by_cases hQ : Q = P
    · subst hQ
      rw [if_pos rfl]
      exact (localization_LshKer_eq_localization_sup hd ha Q).trans (isBasisAt_of_isLocBasis hT Q.1 (hST Q) hB')
    · rw [if_neg fun h => hQ (e.injective h)]
      exact (hd.locP_LshKer_ne ha hQ).trans (isBasisAt_of_isLocBasis hT Q.1 (hST Q) hB)
end GlobalTheory.Mem.Col2.BwLat
