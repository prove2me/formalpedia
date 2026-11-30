-- Prove2me | solution 1 for MazurTransfer.order49_resultant_recurrence6_a2square_row_12
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-06T22:10:43.586396+00:00
-- url     : https://prove2.me/submissions/cd36c5ce-a970-4a46-9265-433f26431987

import Definitions.hex_4b.hex_35.Def_MazurTransfer_Order49Recurrence6StandaloneNormalizedData
import Definitions.hex_3b.hex_b1.Def_MazurTransfer_Order49Recurrence6StandaloneArithmeticData2
import Definitions.hex_02.hex_e9.Def_MazurTransfer_Order49Recurrence6StandaloneA2SquarePartitionData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace MazurTransfer.Order49Standalone



/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows0To2. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 0–2

This file checks rows 0 through 2 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows3To5. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 3–5

This file checks rows 3 through 5 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands0To5. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 0–5

This file checks bands 0 through 5 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows6To8. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 6–8

This file checks rows 6 through 8 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows9To11. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 9–11

This file checks rows 9 through 11 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands6To11. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 6–11

This file checks bands 6 through 11 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows12To14. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 12–14

This file checks rows 12 through 14 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section







































theorem recurrence6A2SquareRow12_eq :
    remainder6Coefficient2NormalizedBlock12 * remainder6Coefficient2Normalized =
      recurrence6A2SquareRow12 := by
  unfold remainder6Coefficient2NormalizedBlock12 remainder6Coefficient2Normalized
  unfold remainder6Coefficient2NormalizedBlock0 remainder6Coefficient2NormalizedBlock1
  unfold remainder6Coefficient2NormalizedBlock2 remainder6Coefficient2NormalizedBlock3
  unfold remainder6Coefficient2NormalizedBlock4 remainder6Coefficient2NormalizedBlock5
  unfold remainder6Coefficient2NormalizedBlock6 remainder6Coefficient2NormalizedBlock7
  unfold remainder6Coefficient2NormalizedBlock8 remainder6Coefficient2NormalizedBlock9
  unfold remainder6Coefficient2NormalizedBlock10 remainder6Coefficient2NormalizedBlock11
  unfold remainder6Coefficient2NormalizedBlock12 remainder6Coefficient2NormalizedBlock13
  unfold remainder6Coefficient2NormalizedBlock14 remainder6Coefficient2NormalizedBlock15
  unfold remainder6Coefficient2NormalizedBlock16 recurrence6A2SquareRow12
  unfold recurrence6A2SquareRow12Band12 recurrence6A2SquareRow12Band13
  unfold recurrence6A2SquareRow12Band14 recurrence6A2SquareRow12Band15
  unfold recurrence6A2SquareRow12Band16 recurrence6A2SquareRow12Band17
  unfold recurrence6A2SquareRow12Band18 recurrence6A2SquareRow12Band19
  unfold recurrence6A2SquareRow12Band20 recurrence6A2SquareRow12Band21
  unfold recurrence6A2SquareRow12Band22 recurrence6A2SquareRow12Band23
  unfold recurrence6A2SquareRow12Band24 recurrence6A2SquareRow12Band25
  unfold recurrence6A2SquareRow12Band26 recurrence6A2SquareRow12Band27
  unfold recurrence6A2SquareRow12Band28 recurrence6A2SquareRow12Band29
  ring







































theorem recurrence6A2SquareRow13_eq :
    remainder6Coefficient2NormalizedBlock13 * remainder6Coefficient2Normalized =
      recurrence6A2SquareRow13 := by
  unfold remainder6Coefficient2NormalizedBlock13 remainder6Coefficient2Normalized
  unfold remainder6Coefficient2NormalizedBlock0 remainder6Coefficient2NormalizedBlock1
  unfold remainder6Coefficient2NormalizedBlock2 remainder6Coefficient2NormalizedBlock3
  unfold remainder6Coefficient2NormalizedBlock4 remainder6Coefficient2NormalizedBlock5
  unfold remainder6Coefficient2NormalizedBlock6 remainder6Coefficient2NormalizedBlock7
  unfold remainder6Coefficient2NormalizedBlock8 remainder6Coefficient2NormalizedBlock9
  unfold remainder6Coefficient2NormalizedBlock10 remainder6Coefficient2NormalizedBlock11
  unfold remainder6Coefficient2NormalizedBlock12 remainder6Coefficient2NormalizedBlock13
  unfold remainder6Coefficient2NormalizedBlock14 remainder6Coefficient2NormalizedBlock15
  unfold remainder6Coefficient2NormalizedBlock16 recurrence6A2SquareRow13
  unfold recurrence6A2SquareRow13Band13 recurrence6A2SquareRow13Band14
  unfold recurrence6A2SquareRow13Band15 recurrence6A2SquareRow13Band16
  unfold recurrence6A2SquareRow13Band17 recurrence6A2SquareRow13Band18
  unfold recurrence6A2SquareRow13Band19 recurrence6A2SquareRow13Band20
  unfold recurrence6A2SquareRow13Band21 recurrence6A2SquareRow13Band22
  unfold recurrence6A2SquareRow13Band23 recurrence6A2SquareRow13Band24
  unfold recurrence6A2SquareRow13Band25 recurrence6A2SquareRow13Band26
  unfold recurrence6A2SquareRow13Band27 recurrence6A2SquareRow13Band28
  unfold recurrence6A2SquareRow13Band29 recurrence6A2SquareRow13Band30
  ring







































theorem recurrence6A2SquareRow14_eq :
    remainder6Coefficient2NormalizedBlock14 * remainder6Coefficient2Normalized =
      recurrence6A2SquareRow14 := by
  unfold remainder6Coefficient2NormalizedBlock14 remainder6Coefficient2Normalized
  unfold remainder6Coefficient2NormalizedBlock0 remainder6Coefficient2NormalizedBlock1
  unfold remainder6Coefficient2NormalizedBlock2 remainder6Coefficient2NormalizedBlock3
  unfold remainder6Coefficient2NormalizedBlock4 remainder6Coefficient2NormalizedBlock5
  unfold remainder6Coefficient2NormalizedBlock6 remainder6Coefficient2NormalizedBlock7
  unfold remainder6Coefficient2NormalizedBlock8 remainder6Coefficient2NormalizedBlock9
  unfold remainder6Coefficient2NormalizedBlock10 remainder6Coefficient2NormalizedBlock11
  unfold remainder6Coefficient2NormalizedBlock12 remainder6Coefficient2NormalizedBlock13
  unfold remainder6Coefficient2NormalizedBlock14 remainder6Coefficient2NormalizedBlock15
  unfold remainder6Coefficient2NormalizedBlock16 recurrence6A2SquareRow14
  unfold recurrence6A2SquareRow14Band14 recurrence6A2SquareRow14Band15
  unfold recurrence6A2SquareRow14Band16 recurrence6A2SquareRow14Band17
  unfold recurrence6A2SquareRow14Band18 recurrence6A2SquareRow14Band19
  unfold recurrence6A2SquareRow14Band20 recurrence6A2SquareRow14Band21
  unfold recurrence6A2SquareRow14Band22 recurrence6A2SquareRow14Band23
  unfold recurrence6A2SquareRow14Band24 recurrence6A2SquareRow14Band25
  unfold recurrence6A2SquareRow14Band26 recurrence6A2SquareRow14Band27
  unfold recurrence6A2SquareRow14Band28 recurrence6A2SquareRow14Band29
  unfold recurrence6A2SquareRow14Band30 recurrence6A2SquareRow14Band31
  ring

end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Rows15To16. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square rows 15–16

This file checks rows 15 through 16 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section















































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands12To17. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 12–17

This file checks bands 12 through 17 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands18To23. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 18–23

This file checks bands 18 through 23 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands24To29. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 24–29

This file checks bands 24 through 29 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square.Bands30To32. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 A2Square bands 30–32

This file checks bands 30 through 32 of an independent arithmetic product for recurrence 6.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section













end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end


/- Source module: MazurTorsion.Kubert.OrderSevenBacktrackingResultantRecurrence6A2Square. Original headers retained. -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/



/-!
# Recurrence 6 certificate: A2Square

This compatibility module combines independently checked row and band
shards for the recurrence-6 A2Square arithmetic product.
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section







end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end

open Polynomial
open MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate


end MazurTransfer.Order49Standalone
open Polynomial
open MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate
theorem solution :
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2NormalizedBlock12 * MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2Normalized =
      MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow12) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2NormalizedBlock13 * MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2Normalized =
      MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow13) ∧
(MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2NormalizedBlock14 * MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.remainder6Coefficient2Normalized =
      MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow14) := by
  exact ⟨MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow12_eq, MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow13_eq, MazurTransfer.Order49Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence6A2SquareRow14_eq⟩
#print axioms solution
