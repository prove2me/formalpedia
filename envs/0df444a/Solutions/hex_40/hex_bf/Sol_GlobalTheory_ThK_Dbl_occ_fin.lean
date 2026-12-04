-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.occ_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:46.300306+00:00
-- url     : https://prove2.me/submissions/f19f5583-3228-45a8-bd67-307f22d83cc4

import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {o : Rep σ Y W} {v : Pl F} {P : Type} [AddCommGroup P] [Module ℂ P]
    [Nontrivial P] {p : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] P} (h1 : (SB _).map p = ⊤) (h2 : augAt o v ≤ LinearMap.ker p) :
    ∃ φ ∈ SB (Fin n × Fin d → Fv F v), φ ∉ augAt o v := by
  obtain ⟨x, hx⟩ := exists_ne (0 : P)
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 (h1 ▸ Submodule.mem_top : x ∈ (SB _).map p)
  exact ⟨φ, hφ, fun h => hx (h2 h)⟩
end GlobalTheory.ThK.Dbl
