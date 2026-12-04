-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.eq_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:34.033213+00:00
-- url     : https://prove2.me/submissions/064fe79b-b98b-4f48-8443-a61400b115c4

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_25.hex_8f.Thm_GlobalTheory_Mem_Col2_LevRead_eq_of_be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (p : DecoF E n ST SG Q) {h h' : GLG E n SG} {c c' : GLQ E n Q}
    (e : ((1, h, c) : UF E n × GLG E n SG × GLQ E n Q) • p = ((1, h', c') : UF E n × GLG E n SG × GLQ E n Q) • p) : h = h' :=
  funext fun w => Units.ext (eq_of_be p w fun v _ => congrArg (fun q : DecoF E n ST SG Q => q.deco.1.be w v) e)
end GlobalTheory.Mem.Col2.LevRead
