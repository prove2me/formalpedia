-- Prove2me | solution 1 for CompanionTheory.L3H.emb_mem_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:19:00.166146+00:00
-- url     : https://prove2.me/submissions/fe68b2aa-da4c-4061-87c6-8b1884e33cd3

import Definitions.hex_17.hex_b3.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsDenFin
import Definitions.hex_3a.hex_9b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeA
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Theorems.hex_69.hex_d5.Thm_CompanionTheory_L3H_triv_compl
import Theorems.hex_68.hex_d4.Thm_CompanionTheory_Split_emb_triv
import Theorems.hex_92.hex_b7.Thm_CompanionTheory_Split_loc_emb
import Theorems.hex_54.hex_bc.Thm_CompanionTheory_Split_mem_Umax_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.UG Formalism.L2 CompanionTheory.Split CompanionTheory.HeckeA
noncomputable section
open CompanionTheory CompanionTheory.L3H
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
local notation3 "L⁺" => maximalRealSubfield L
variable (s : SplitPlace L) (n)
variable {n}
variable {s}
namespace CompanionTheory.L3H
theorem _root_.solution {J : Subgroup (Formalism.AUTREP.GAf L n)} {χ : J →* ℂˣ} {B : Set (HeightOneSpectrum (𝓞 L⁺))}
    (hJ : NG.HypOutside J χ B) (hs : s.v ∉ B) (h : GL (Fin n) (s.v.adicCompletion L⁺)) :
    emb s n h ∈ J ↔ h ∈ KL s n := by
  rw [(hJ _ (triv_compl s hs (emb_triv s h))).1, mem_Umax_iff s (emb_triv s h), loc_emb]
end CompanionTheory.L3H
