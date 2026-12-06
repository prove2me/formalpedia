-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.ok_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:17.060153+00:00
-- url     : https://prove2.me/submissions/7a56597e-ae38-42a2-a008-0a49cc60a73e

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_a1.hex_8e.Thm_GlobalTheory_LvT_Pts_exists_smul_of_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) {e : Deco E n ST ∅} (he : e.Ok)
    (h : ∀ w : SG, localization₂ w.1.asIdeal d.N = localization₂ w.1.asIdeal e.N) : (⟨e.N, e.f, d.be⟩ : Deco E n ST SG).Ok := by
  refine ⟨he.lat, he.uni, he.f_add, he.f_smul, he.f_off, he.f_ne,
    fun w x hx y hy => hd.be_add w x ((h w).ge hx) y ((h w).ge hy), fun w a x hx => hd.be_smul w a x ((h w).ge hx),
    fun w x hx => hd.be_off w x fun h' => hx ((h w).le h'), fun w c => ?_, fun w x hx h0 => ?_⟩
  · obtain ⟨x, hx, hc⟩ := hd.be_surj w c
    obtain ⟨s, hs, hx'⟩ := (memLoc _ _ _).1 ((h w).le (le_locP w.1 _ hx))
    haveI := w.1.isMaximal
    obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (mk_ne_zero hs)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨t • s • x, e.N.smul_mem _ hx', ?_⟩
    show d.be w (t • s • x) = c
    rw [smul_smul, hd.be_smul w _ x (le_locP w.1 _ hx), map_mul, mul_comm, hb, one_smul, hc]
  · have hx1 : x ∈ localization₂ w.1.asIdeal d.N := (h w).ge (le_locP w.1 _ hx)
    obtain ⟨s, hs, hx'⟩ := (memLoc _ _ _).1 hx1
    have h1 := hd.be_ker w _ hx' (by rw [hd.be_smul w s x hx1, show d.be w x = 0 from h0, smul_zero])
    obtain ⟨a, ha, hle⟩ := exists_smul_of_le hd.lat.fg ((le_locP w.1 d.N).trans (h w).le)
    refine mem_smul_of_loc (M := e.N) hx (mul_notMem ha hs) ?_
    rw [mul_smul]
    refine Submodule.smul_induction_on h1 (fun r hr z hz => ?_) (fun y z hy hz => ?_)
    · rw [smul_comm]; exact Submodule.smul_mem_smul hr (hle z hz)
    · rw [smul_add]; exact Submodule.add_mem _ hy hz
end GlobalTheory.LvT.Pts
