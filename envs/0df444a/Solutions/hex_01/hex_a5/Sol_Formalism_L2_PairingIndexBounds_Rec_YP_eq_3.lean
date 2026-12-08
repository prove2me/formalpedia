-- Prove2me | solution 3 for Formalism.L2.PairingIndexBounds.Rec.YP_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:43:32.505778+00:00
-- url     : https://prove2.me/submissions/eefaee13-7e7e-4807-8efd-07d9ebc1274b

import Definitions.hex_98.hex_25.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_ModelXiNZOf
import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem solution (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) : YP D P L L' = hatY P (YYl D L L') := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold YYl; first | rfl | omega | ring | norm_num | simp_all | grind)
