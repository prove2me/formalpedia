-- Prove2me | solution 1 for Formalism.L2.Col.tam_locP_L_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:46:32.336412+00:00
-- url     : https://prove2.me/submissions/82b6b0fc-80dc-4c98-b543-30fdb16e09a1

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_d8.hex_d7.Thm_Formalism_L2_Col_Deco_Ok_L_le_N
import Theorems.hex_88.hex_97.Thm_Formalism_L2_Col_Deco_Ok_smul_N_mem_L
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Col_localizationAt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (Q : HeightOneSpectrum (𝓞 E)) (hQ : Q ∉ ST) :
    localization₂ Q.asIdeal d.L = localization₂ Q.asIdeal d.N := by
  classical
  have hex : ∀ P : ST, ∃ a ∈ P.1.asIdeal, a ∉ Q.asIdeal := fun P =>
    exists_mem_notMem (P := P.1) (Q := Q) fun e => hQ (e ▸ P.2)
  choose a ha ha' using hex
  refine le_antisymm (localizationAt_mono Q hd.L_le_N) (localization_le_of_smul_mem (a := ∏ P : ST, a P) ?_ fun x hx =>
    hd.smul_N_mem_L (fun P => Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ P)) (ha P)) hx)
  intro h
  obtain ⟨P, -, hP⟩ := (Ideal.IsPrime.prod_mem_iff (hp := Q.isPrime)).1 h
  exact ha' P hP
end Formalism.L2.Col
