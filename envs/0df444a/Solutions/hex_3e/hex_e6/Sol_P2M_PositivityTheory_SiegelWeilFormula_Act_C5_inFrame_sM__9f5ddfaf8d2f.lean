-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:51:54.244238+00:00
-- url     : https://prove2.me/submissions/b563bf38-c213-4aa6-a1f9-8756d7c8da7c

import Definitions.hex_3e.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EllA
import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Theorems.hex_eb.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sig2
import Theorems.hex_b2.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sB_cond
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_ThK_Dbl_An_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution (b : Fin L.n → AE F E) : inFrame d.b (sM R L b) = bMat (sB R L b) := by
  have hex : ∃ x : d.G, inFrame d.b x = bMat (sB R L b) :=
    ⟨⟨kfour.nU d.b (sB R L b), kfour.nU_mem (sig2 d) R.hε (sB_cond b)⟩, kfour.inFrame_nU _ _⟩
  unfold sM elt
  rw [dif_pos hex]
  exact hex.choose_spec
end PositivityTheory.SiegelWeilFormula.Act.C5
