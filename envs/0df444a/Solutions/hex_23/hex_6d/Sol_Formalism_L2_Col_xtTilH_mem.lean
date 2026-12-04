-- Prove2me | solution 1 for Formalism.L2.Col.xtTilH_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:28.364675+00:00
-- url     : https://prove2.me/submissions/a22f19f5-3eb6-4229-b5c4-213d0fcf8884

import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_bf.hex_33.Def_Formalism_LocalToGlobal_Columns_XtLamGvSCongr
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (hN : N = n + 1) (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (w : HeightOneSpectrum (𝓞 E)) (v : Sp E N) :
    v ∈ (DecoSet.tilH (ST := ST) hN pi d).1.at w ↔
      (fun i : Fin n => v ⟨i.1, by omega⟩) ∈ d.1.at w ∧ IntAt w (v ⟨n, by omega⟩) := by
  subst hN
  have hOk := Deco.Ok.til (ST := ST) d.2 hT hG
  have htil : DecoSet.tilH (ST := ST) rfl pi d = ⟨d.1.til (ST := ST) pi, hOk⟩ := by
    show DecoSet.til (ST := ST) pi d = _
    unfold DecoSet.til
    rw [dif_pos hOk]
  rw [htil]
  show v ∈ localization₂ w.asIdeal (tilN d.1.N) ↔ _
  rw [mem_localization_tilN]
  rfl
end Formalism.L2.Col
