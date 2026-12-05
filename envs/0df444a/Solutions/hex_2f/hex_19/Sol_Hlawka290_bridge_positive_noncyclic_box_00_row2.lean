-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_00_row2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:09:59.210245+00:00
-- url     : https://prove2.me/submissions/46529736-b9f0-42e9-b342-950308878818

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00

set_option Elab.async false

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p485_supportWords : Array ℕ := #[947855750026111009429183434219525628075128083085940667485590027418542626004441128722001114047456279331187518505292763105228936294313941201742321005227518662215929058420856462593976563593701875932728472349302531555847966458175548479351494245104867884977269681212766638109274438617812628199493048710955221705800344356298644159604078344966091092970167189990079838795885834000095093551570770825163902819743098213119551,
  594184678837429529808810542420221791868159182668108434203992120451727377970765825874993976373037910837310018108526994097309060663]

private def p485_model : ClippedChartReplay 64 21 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p485_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p485_tree : ScopedClippedTree 21 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087739784332780043304262763718270530757655908359992262193599283205678668156645442951160787702237414687668422096909219720593396245679075888341326084780314622772110524371851988482903414854990005898808886850078858625585449604355472386062682680066304 (-889089340257644019/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066432560963414295332823077364693659405634089349736934349334238159093247490030914295617655500314511758915480544399802192548966779220080349067493513189178471277054843552765828169275147850196476785659890981170532419556237110302133775361060180459777 (-882954086910943113/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066272190006917231237845092030493612036897509399142506545859770410160861579844175739542860771057582746057532730645742793659988919283483697974661212746241271083382325941428200745625201845232188866328265467941042590517243794495397816966518919237760 (-882907908635750901/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082082781541354055460626295758272893076342460218268516554167362022352063319229956798263114605026379036286821450832286941307510540282593277299099285361978825000147871724626601884500159896907870141670309706976521892282046162401394957350045591249026 (-887460457202419119/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084072168019244754857081707177449765608736263358585707712594462742782726043359297486488784307589122225730187922300669044997495439157642541963413743773324166774803107499085876567665894036222087102683297598234764638154689437958443591546615837880450 (-17760665730148429327/5000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082250289357049011945925597573393242088056849239107589688415297933969706531559067973631924439223610505838316487646877111996861926371087219486509780554428058415230105503178776807731164298860759576781694949978524018538581582624215247324158326866176 (-443754339485362827/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082762736684988172445763009570650124897122139956335479349377715545931666616839295568995736511924894994111334880982935627851009371083851957630941635754738777512771163793098268934018078298802527888392416244638465706118266377098451554796320850837764 (-887656266650284371/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065229505296907052420989429538148667133034974711747890335476691750152747556384036698628168413939501567822728167362888668400089728517636479085494870983916735605783391251900197163250664667325442143317011327799979342973053767741796830669059264479493 (-220651924397721741/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3064951949196138236305324612579600085177891126232819911358724283174579337708502154365745456578591243860887946608412950932312948111185054162463666063245932525854493673460936988274038120297759112371432748950044214626123778718029928576512205505036550 (-882527795194466163/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069532927205389637944705800352779192556318861376734210556126331505796868678802695147388301090715651981596719601584956801738001940740812277573716828585410865598058393490757144913180457508093734251404842783184241985886948181027290913587736399970567 (-220961703254324117/62500000000000000:ℚ) true)))

private theorem p485_cap_checked : ∀ j,ClippedCapPowers.Valid (p485_model.capPower j) (p485_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p485_support_checked : ∀ j,((p485_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 21,((p485_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p485_packedTree0 : ScopedClippedTree 21 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087739784332780043304262763718270530757655908359992262193599283205678668156645442951160787702237414687668422096909219720593396245679075888341326084780314622772110524371851988482903414854990005898808886850078858625585449604355472386062682680066304 (-889089340257644019/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066432560963414295332823077364693659405634089349736934349334238159093247490030914295617655500314511758915480544399802192548966779220080349067493513189178471277054843552765828169275147850196476785659890981170532419556237110302133775361060180459777 (-882954086910943113/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066272190006917231237845092030493612036897509399142506545859770410160861579844175739542860771057582746057532730645742793659988919283483697974661212746241271083382325941428200745625201845232188866328265467941042590517243794495397816966518919237760 (-882907908635750901/250000000000000000:ℚ) true)))

private theorem p485_packedTree0OK : p485_packedTree0.check p485_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p485_packedTree1 : ScopedClippedTree 21 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082082781541354055460626295758272893076342460218268516554167362022352063319229956798263114605026379036286821450832286941307510540282593277299099285361978825000147871724626601884500159896907870141670309706976521892282046162401394957350045591249026 (-887460457202419119/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084072168019244754857081707177449765608736263358585707712594462742782726043359297486488784307589122225730187922300669044997495439157642541963413743773324166774803107499085876567665894036222087102683297598234764638154689437958443591546615837880450 (-17760665730148429327/5000000000000000000:ℚ) true))

private theorem p485_packedTree1OK : p485_packedTree1.check p485_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p485_packedTree2 : ScopedClippedTree 21 8 :=
  .split 0 true p485_packedTree0 p485_packedTree1

private theorem p485_packedTree2OK : p485_packedTree2.check p485_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree0OK,p485_packedTree1OK⟩

private def p485_packedTree3 : ScopedClippedTree 21 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082250289357049011945925597573393242088056849239107589688415297933969706531559067973631924439223610505838316487646877111996861926371087219486509780554428058415230105503178776807731164298860759576781694949978524018538581582624215247324158326866176 (-443754339485362827/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082762736684988172445763009570650124897122139956335479349377715545931666616839295568995736511924894994111334880982935627851009371083851957630941635754738777512771163793098268934018078298802527888392416244638465706118266377098451554796320850837764 (-887656266650284371/250000000000000000:ℚ) true))

private theorem p485_packedTree3OK : p485_packedTree3.check p485_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p485_packedTree4 : ScopedClippedTree 21 8 :=
  .split 2 true p485_packedTree2 p485_packedTree3

private theorem p485_packedTree4OK : p485_packedTree4.check p485_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree2OK,p485_packedTree3OK⟩

private def p485_packedTree5 : ScopedClippedTree 21 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065229505296907052420989429538148667133034974711747890335476691750152747556384036698628168413939501567822728167362888668400089728517636479085494870983916735605783391251900197163250664667325442143317011327799979342973053767741796830669059264479493 (-220651924397721741/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3064951949196138236305324612579600085177891126232819911358724283174579337708502154365745456578591243860887946608412950932312948111185054162463666063245932525854493673460936988274038120297759112371432748950044214626123778718029928576512205505036550 (-882527795194466163/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069532927205389637944705800352779192556318861376734210556126331505796868678802695147388301090715651981596719601584956801738001940740812277573716828585410865598058393490757144913180457508093734251404842783184241985886948181027290913587736399970567 (-220961703254324117/62500000000000000:ℚ) true))

private theorem p485_packedTree5OK : p485_packedTree5.check p485_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p485_packedTree6 : ScopedClippedTree 21 8 :=
  .split 1 true p485_packedTree4 p485_packedTree5

private theorem p485_packedTree6OK : p485_packedTree6.check p485_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree4OK,p485_packedTree5OK⟩

private theorem p485_tree_checked : p485_tree.check p485_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p485_tree=p485_packedTree6 from rfl]
  exact p485_packedTree6OK

private theorem p485_numeric300PositiveNoncyclic3d1To301d100Off20MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p485_model.core.parameters p X p485_model.core.orders p485_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p485_model.core.signs i (p485_model.core.orders i 0))
    (bank : p485_tree.BanksSound p485_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p485_model.core.orders p485_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p485_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p485_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p485_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p485_cap_checked,fun j => Fin.elim0 j⟩ ranges p485_tree bank p485_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off20MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p485_model.core.parameters.k:ℝ) (p485_model.core.parameters.A:ℝ)
      (p485_model.core.parameters.d:ℝ) (pairOrbitRow P) p485_model.core.orders p485_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p485_model.core.orders p485_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p485_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p485_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p485_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p485_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p485_model.core.parameters.firstTail:ℝ)+(p485_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p485_model.core.signs i (p485_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p485_numeric300PositiveNoncyclic3d1To301d100Off20MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off20MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off20MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p487_supportWords : Array ℕ := #[838376600024764820261271676520292838908437230560761040538012469478500117798262118463203366672467345386166260879445407948021737520180249764933928093909015403370195262433519357504191465506658890641904057264439255855685068986576244000073394515623360994810717691661626140511022719474952654937928653982784745529601146107477259843143053943434625558251257958647731964621955820343477890792932079241017451997898425881400577,
  967231268652206876613313770180067042509103875335717120385931768126907262729061662468101334436818741553897457196190287276249775833228667977270126212970021445293445340381917593448062709865577864323152711997015163761575851258598155122531102328264687785428291209913557178318849883469665177129098814816189961174354634481867541914640441665825059415473258265060148237268459158190204548415616236761115164617599977044905483,
  4370450822385559240544801102578078019497338852786237029070468338986624043299671930999635804915077766665263158603893030602185178099666473248019851209247869931788716293902000630249170578870136555064748362512865233546874748763656577598027679190446412459438949097]

private def p487_model : ClippedChartReplay 64 42 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p487_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p487_tree : ScopedClippedTree 42 9 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087461681246452546888807523495797224402790368208905641370970887580769573910324458294046312950410216928264801932926615423462635935615374625722812857164742171425761097607155663562951326316492640556297553941733152279693048209065616348133999072563330 (-222252313897240073157/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089538871930019845785443932760614294965206578614781716730971966634119935377900580254523659744030333573814162460519184510587758795523331887800148447196633502735386775719242782830637188385960862252845712339876765107920958336757882060103371780391169 (-444803675760377397/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090101433553931395965623473113970154392244651343135828855746325319490974267690131586630355159882812424086012039569147262654408835848003714351596793520215722425903479765120657134012780861623559678898467457750358364296542039250132163562189362168066 (-17795387643723681/5000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086345049298258454571937444156356250500539825834493205298308448165324750526165455954717218247855197576320366998634567968535673501918200078890842950833485224738112676113089215149591849745442589271353625838793381029241775444654700720832995688177794 (-177737547683714911/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078704208025325358367983856478573099990059740161947928010631030801079361746554982427972652244553225892792558208942711266180680933512938275837281457040699914354877517700734684601340032344361315700083176995794384968055369943029076613883727167381634 (-110810950987519871/31250000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076275540049736973763690497682792324394711531851065787214699106630354041209824020605092543998073095253333358701867894271121969039864249124345807033508233504089342046519088870787640451121778118430503951940049393709866158913445195208995560582152448 (-442894152989001969/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072552756335542822169117564301076105773296509437499079615369642963002537258699369275997682488860135118419642290942083784511485654849696296360290549056601558368161656721997274961154330917635718755323918718303671675679018661043145889625916564799618 (-35388654261724293/10000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085222348415054044876061523657763785923466102268250474809257206981297972175329661362855541305465647311073596177699517458578330714855288475164230516839283987810295593333391818943368117390085284212520948327248042784353236254510430650175164120150146 (-222091117645550845293/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086716452492783968007334563412324059236207543570129761286999854143233769439707532455162053380186056853159777496512832165649428927914511396171802468133070719065614183639629701199898629487057910614506534483615054306765159213830741135263159056367878 (-222198669305478795391/62500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076891237413660638884485611084038809901374556061290298214625502869915083998759024503573366896075511104983760490244092806577378853431347024075451798720728962969058809352184804279317379122897319990904377068345280116931729941062339835787430811533576 (-885965590146785973/250000000000000000:ℚ) true)))

private theorem p487_cap_checked : ∀ j,ClippedCapPowers.Valid (p487_model.capPower j) (p487_model.caps j) (3:ℚ) := by
  decide +kernel

private def p487_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤42) (j : Fin n) :
    Fin 42 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p487_supportThrough32 : ∀ j : Fin 32,((p487_model.core.support (p487_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p487_model.core.support (p487_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p487_supportThrough42 : ∀ j : Fin 10,((p487_model.core.support (p487_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 10,((p487_model.core.support (p487_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p487_support_checked : ∀ j,((p487_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p487_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p487_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h42 : j.val<42
  · let offset : Fin 10 := ⟨j.val-32,by omega⟩
    have atIndex : p487_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p487_supportThrough42 offset
    rwa [atIndex] at valid
  omega

private def p487_packedTree0 : ScopedClippedTree 42 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087461681246452546888807523495797224402790368208905641370970887580769573910324458294046312950410216928264801932926615423462635935615374625722812857164742171425761097607155663562951326316492640556297553941733152279693048209065616348133999072563330 (-222252313897240073157/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089538871930019845785443932760614294965206578614781716730971966634119935377900580254523659744030333573814162460519184510587758795523331887800148447196633502735386775719242782830637188385960862252845712339876765107920958336757882060103371780391169 (-444803675760377397/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090101433553931395965623473113970154392244651343135828855746325319490974267690131586630355159882812424086012039569147262654408835848003714351596793520215722425903479765120657134012780861623559678898467457750358364296542039250132163562189362168066 (-17795387643723681/5000000000000000:ℚ) true)))

private theorem p487_packedTree0OK : p487_packedTree0.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p487_packedTree1 : ScopedClippedTree 42 9 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086345049298258454571937444156356250500539825834493205298308448165324750526165455954717218247855197576320366998634567968535673501918200078890842950833485224738112676113089215149591849745442589271353625838793381029241775444654700720832995688177794 (-177737547683714911/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078704208025325358367983856478573099990059740161947928010631030801079361746554982427972652244553225892792558208942711266180680933512938275837281457040699914354877517700734684601340032344361315700083176995794384968055369943029076613883727167381634 (-110810950987519871/31250000000000000:ℚ) true))

private theorem p487_packedTree1OK : p487_packedTree1.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p487_packedTree2 : ScopedClippedTree 42 9 :=
  .split 0 true p487_packedTree0 p487_packedTree1

private theorem p487_packedTree2OK : p487_packedTree2.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree0OK,p487_packedTree1OK⟩

private def p487_packedTree3 : ScopedClippedTree 42 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076275540049736973763690497682792324394711531851065787214699106630354041209824020605092543998073095253333358701867894271121969039864249124345807033508233504089342046519088870787640451121778118430503951940049393709866158913445195208995560582152448 (-442894152989001969/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072552756335542822169117564301076105773296509437499079615369642963002537258699369275997682488860135118419642290942083784511485654849696296360290549056601558368161656721997274961154330917635718755323918718303671675679018661043145889625916564799618 (-35388654261724293/10000000000000000:ℚ) true))

private theorem p487_packedTree3OK : p487_packedTree3.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p487_packedTree4 : ScopedClippedTree 42 9 :=
  .split 2 true p487_packedTree2 p487_packedTree3

private theorem p487_packedTree4OK : p487_packedTree4.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree2OK,p487_packedTree3OK⟩

private def p487_packedTree5 : ScopedClippedTree 42 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085222348415054044876061523657763785923466102268250474809257206981297972175329661362855541305465647311073596177699517458578330714855288475164230516839283987810295593333391818943368117390085284212520948327248042784353236254510430650175164120150146 (-222091117645550845293/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086716452492783968007334563412324059236207543570129761286999854143233769439707532455162053380186056853159777496512832165649428927914511396171802468133070719065614183639629701199898629487057910614506534483615054306765159213830741135263159056367878 (-222198669305478795391/62500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076891237413660638884485611084038809901374556061290298214625502869915083998759024503573366896075511104983760490244092806577378853431347024075451798720728962969058809352184804279317379122897319990904377068345280116931729941062339835787430811533576 (-885965590146785973/250000000000000000:ℚ) true))

private theorem p487_packedTree5OK : p487_packedTree5.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p487_packedTree6 : ScopedClippedTree 42 9 :=
  .split 1 true p487_packedTree4 p487_packedTree5

private theorem p487_packedTree6OK : p487_packedTree6.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree4OK,p487_packedTree5OK⟩

private theorem p487_tree_checked : p487_tree.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p487_tree=p487_packedTree6 from rfl]
  exact p487_packedTree6OK

private theorem p487_numeric300PositiveNoncyclic3d1To301d100Off20MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p487_model.core.parameters p X p487_model.core.orders p487_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p487_model.core.signs i (p487_model.core.orders i 0))
    (bank : p487_tree.BanksSound p487_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p487_model.core.orders p487_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p487_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p487_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p487_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p487_cap_checked,fun j => Fin.elim0 j⟩ ranges p487_tree bank p487_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off20MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p487_model.core.parameters.k:ℝ) (p487_model.core.parameters.A:ℝ)
      (p487_model.core.parameters.d:ℝ) (pairOrbitRow P) p487_model.core.orders p487_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p487_model.core.orders p487_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p487_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p487_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p487_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)+(p487_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p487_model.core.signs i (p487_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p487_numeric300PositiveNoncyclic3d1To301d100Off20MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off20MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off20MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p489_supportWords : Array ℕ := #[947347865847319774363380246110226429339782222308056763045206984059501777910399630185913388146293336655338553401018326938835870717625677326476884756873326755262214552078704938344032943457614873799384461509030118437259491400902558591829888041563256223338974251533284862977108944731033793500931082119974147354554104918341075096859699045063910690010109382992687721814112886485805660561150237731779165671138625043549286,
  27542558630493647127890794908886976141426645211994221329031362626784649393731349862797646946907765598381876011417477743232139158349262577307324698599945655059824184877247662331745740940794742829553582319150835272819554098620971197725577854483250224921732927634464470890873072944260903857966512805789585033934611]

private def p489_model : ClippedChartReplay 64 28 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p489_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p489_tree : ScopedClippedTree 28 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090093072488958519189846334889864326640035601781703213817770605986451524815550202160357412420321703244141934956495409860406315540119464658960429012213449837598518995163437936332666667325625776133370685755834140573431167368153389857830462045946112 (-3475652134948184597/976562500000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084146948759231996465834016857304725286002045926530074531987509265348371442850122416962348085469521673435243244008385583472438318422562218331558486046887883064077439457461232107979941563323687499856079358549821454629404785297876101215746248474881 (-173448207597072503/48828125000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3048950850405600004138947345481495308245626499236286546208995781099813661883770195268042771554106404714298668578608853859216603944990134307817856978585504437625205396152260366252641356531467321081731346669216077029090701553517701517092853447983232 (-877920382083492987/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3047741074630796773041722558290886694770645237567920252634084648454139045139475666810679847504085282687262264300381850522572805481025952535066065218931317605695556655778960022646818000463393697441540540499523001653446916645868164531596645107179650 (-877572047670908511/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3047741074630796773041722558290886694770645237567920252634084648454139045139475666810679847504085282687262264300381850522572805258938852343396598319948430992533591220826127325264868178242001309753612097423008308573278560718396525376519966622687362 (-877572054511689693/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088061073231332475628718993868760144255257573853147451850372400047243176536223774336229934676610994648334187464550970429513583717038626496277686316190211231617176084744478438958623992790454447417970946954985208527003680215447634084779823039643906 (-35567274099928791/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3058799299347512521406317246997214832683224774333794214579198631354099484343380128934598991163345725807833531954066897196669796039801583990881997125772301646296832311934570914232241125752693131146022785721334975250373938937262840267328863843782786 (-440378082936789757/125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080364439431387323236614206004897110919856163494180399683820722993936752117609929656482271208774281458595606848102363007498554029452723389811819954835155137729375181493033517445006172756889642638560079528629073350766498148270960511098627354439941 (-177393134151081488449/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046944663656969776248984855427894232594273524898640623109527834415299596760811532049803798925432448805150392968963682612675496155348094106916952543963532606048577482856873428668660282508170258531526220329232934184837716744560433856548201951150208 (-877342714351250947/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080530749088238613552665305650821903223049411265457356741318257849616177474326341302454527461013628113363644585248757227866653122170355149558084004916259392947648633149724199981470407760479909728839508674759520114585536572872574949274766495580423 (-887013565699157523/250000000000000000:ℚ) true)))

private theorem p489_cap_checked : ∀ j,ClippedCapPowers.Valid (p489_model.capPower j) (p489_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p489_support_checked : ∀ j,((p489_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 28,((p489_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p489_packedTree0 : ScopedClippedTree 28 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090093072488958519189846334889864326640035601781703213817770605986451524815550202160357412420321703244141934956495409860406315540119464658960429012213449837598518995163437936332666667325625776133370685755834140573431167368153389857830462045946112 (-3475652134948184597/976562500000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084146948759231996465834016857304725286002045926530074531987509265348371442850122416962348085469521673435243244008385583472438318422562218331558486046887883064077439457461232107979941563323687499856079358549821454629404785297876101215746248474881 (-173448207597072503/48828125000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3048950850405600004138947345481495308245626499236286546208995781099813661883770195268042771554106404714298668578608853859216603944990134307817856978585504437625205396152260366252641356531467321081731346669216077029090701553517701517092853447983232 (-877920382083492987/250000000000000000:ℚ) true)))

private theorem p489_packedTree0OK : p489_packedTree0.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p489_packedTree1 : ScopedClippedTree 28 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3047741074630796773041722558290886694770645237567920252634084648454139045139475666810679847504085282687262264300381850522572805481025952535066065218931317605695556655778960022646818000463393697441540540499523001653446916645868164531596645107179650 (-877572047670908511/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3047741074630796773041722558290886694770645237567920252634084648454139045139475666810679847504085282687262264300381850522572805258938852343396598319948430992533591220826127325264868178242001309753612097423008308573278560718396525376519966622687362 (-877572054511689693/250000000000000000:ℚ) true))

private theorem p489_packedTree1OK : p489_packedTree1.check p489_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p489_packedTree2 : ScopedClippedTree 28 8 :=
  .split 0 true p489_packedTree0 p489_packedTree1

private theorem p489_packedTree2OK : p489_packedTree2.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree0OK,p489_packedTree1OK⟩

private def p489_packedTree3 : ScopedClippedTree 28 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088061073231332475628718993868760144255257573853147451850372400047243176536223774336229934676610994648334187464550970429513583717038626496277686316190211231617176084744478438958623992790454447417970946954985208527003680215447634084779823039643906 (-35567274099928791/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3058799299347512521406317246997214832683224774333794214579198631354099484343380128934598991163345725807833531954066897196669796039801583990881997125772301646296832311934570914232241125752693131146022785721334975250373938937262840267328863843782786 (-440378082936789757/125000000000000000:ℚ) true))

private theorem p489_packedTree3OK : p489_packedTree3.check p489_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p489_packedTree4 : ScopedClippedTree 28 8 :=
  .split 2 true p489_packedTree2 p489_packedTree3

private theorem p489_packedTree4OK : p489_packedTree4.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree2OK,p489_packedTree3OK⟩

private def p489_packedTree5 : ScopedClippedTree 28 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080364439431387323236614206004897110919856163494180399683820722993936752117609929656482271208774281458595606848102363007498554029452723389811819954835155137729375181493033517445006172756889642638560079528629073350766498148270960511098627354439941 (-177393134151081488449/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3046944663656969776248984855427894232594273524898640623109527834415299596760811532049803798925432448805150392968963682612675496155348094106916952543963532606048577482856873428668660282508170258531526220329232934184837716744560433856548201951150208 (-877342714351250947/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3080530749088238613552665305650821903223049411265457356741318257849616177474326341302454527461013628113363644585248757227866653122170355149558084004916259392947648633149724199981470407760479909728839508674759520114585536572872574949274766495580423 (-887013565699157523/250000000000000000:ℚ) true))

private theorem p489_packedTree5OK : p489_packedTree5.check p489_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p489_packedTree6 : ScopedClippedTree 28 8 :=
  .split 1 true p489_packedTree4 p489_packedTree5

private theorem p489_packedTree6OK : p489_packedTree6.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p489_packedTree4OK,p489_packedTree5OK⟩

private theorem p489_tree_checked : p489_tree.check p489_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p489_tree=p489_packedTree6 from rfl]
  exact p489_packedTree6OK

private theorem p489_numeric300PositiveNoncyclic3d1To301d100Off21MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p489_model.core.parameters p X p489_model.core.orders p489_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p489_model.core.signs i (p489_model.core.orders i 0))
    (bank : p489_tree.BanksSound p489_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p489_model.core.orders p489_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p489_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p489_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p489_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p489_cap_checked,fun j => Fin.elim0 j⟩ ranges p489_tree bank p489_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off21MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p489_model.core.parameters.k:ℝ) (p489_model.core.parameters.A:ℝ)
      (p489_model.core.parameters.d:ℝ) (pairOrbitRow P) p489_model.core.orders p489_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p489_model.core.orders p489_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p489_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p489_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p489_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p489_model.core.parameters.firstTail:ℝ)+(p489_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p489_model.core.signs i (p489_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p489_numeric300PositiveNoncyclic3d1To301d100Off21MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off21MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off21MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p491_supportWords : Array ℕ := #[411908095313436234107906183199690799779679034135765663715000463561512325109137563201609668632324640146045063574676066460035880479159007899794729940179402350151047429847463709402909772455181687000088774563206840021418667558143131580214251182973251233544549961075981132214015672612231072829232898558201372656969566684261019081792459917734948289798843758463198475127218728862326128348258332136947790015867145227932929,
  418020748189016678932450387647826107967317466792396979270562066558195982657185675240679120087292340665103393272948843431694397240054291525390626919836412625315552324146092734391229404756278650541430315801430134148994566705355276358935650540635827218538837366536130916792127012179329076034989101077676955264439598705419491692696931607642334289561731631718009276601390351479015329504225530806404167875596226804064952,
  951564487046231211134766295567894594992833326604602676987630419764414599673490420252116739198299935298033587341187733481203511965372950855620661465145767244202667973982911098010636115689933852731962812128593708003163080898886626614110638352790459896617302632860795884347192154725695353460375429265552723683973257464034802754206487305874690722158049385367036964512076263062049173715265399670343565840435901781796143,
  913811900596248922864090230335296837824789763623655371968483287927041104921805123626670681674832761495668653085419788206894720046422609352618058608052699364068505157448637953221328312065286482744141617647896936847880067169840947641011950276448592823453841588267621359806018501248969497303311726049526335144144221495137853784221188941847052464686930252904348035877492130389613084082973686092344172088704988107916839,
  129873292019242021705890455485928009987711243088004065383982917206123024294665618625531075490566189077287862086898069730466263098155401824938487375017840126]

private def p491_model : ClippedChartReplay 64 70 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p491_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980657372841/5000000000000:ℚ),(11312456349/312500000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p491_tree : ScopedClippedTree 70 9 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088978498248344318652396155874996878111267028424051293166040966167657548012427893708833274199493754979500390104311511150799168008816240870469329498086315904859796278376165033546572562176499813988054476364232461079925146639956063773827147277762689 (-444722998655985953/125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089895272092070848625783343496606319638148981038387634389743858137096327646750592051315481041894266383575733930466048833949663710679546547337579543289925102671990865621268659358602529441632234834025772371655983664896788973886585391140984599740674 (-889709976302236741/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087938366137608828089564487490928814188248495950967955095038535561255812938211570193601268302017532332616501137300328110161118508638937465195674857323073229081717233480481785358021645265002988973897723866687235869611821575984756924025194624712963 (-889146502013000187/250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089739485395496856989379639196533160625017858632007122554303920210488676143418112006724993581969993866210396638977297820309645336897709973419940472480359834884345622183288735156804657179526966632575127966368265307268012191174616164211283200843905 (-27802035159891401/7812500000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089893813463913586078032302275903288942994163889430031797116727292025638512182800391482171244819469973092463704796606194643055305341305996688546481221500623359158002883394637505623907469424186275403898177148253859216686450873599389768456961130754 (-889709567256295059/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088159686913531863075695154065975594355595580688607263151139017078039643980382321286432943393547001817314590015423634884543827963121153849819848311100543837069709323473608240921727652999194925227592896377164002043186856606042017152245905847353603 (-177842045167874229/50000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089945620810425670264591869057310479502864828934639486041536311942820408673633282431838018890405903618363384110429298834823031755129315138497939810724515888459024616921488640943649604901096840706247037823600136144584472467453710307151126660898946 (-111215561403238091/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089798090991097932730076718855516268355542525375560211123274988008120689518239989367816535713635428044441725566530639714014920606542116658762011107279036217290929886042545065020090781242543133591112491419608916779910724761105733295372186356740226 (-444840998229614357/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083028180962665910389310282003024729674939208207033654015457176374847985980673411679066488052340629948253751279272453974271504977795641906681200569934695816699987819866965178927991197697590528953626873678355251204187480955307544171060932675936385 (-346770577779409049/97656250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082214370638677950922480084956325222212616829971176478062945797656041572358137669220001347312117305221167529793903471044459655208406904778423147990114293427888890488567995447220550497449115266626414866839786058556740043040776250702763819157901441 (-443749171422939699/125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083731369969089656691802191469631568761377316336963911661634057198629237903940034751876720057451663145338013991504544495061151905729885780448411759302382531086144185240538375502701120101701593116037654518952366934520084618806329211024123027067010 (-887935150813699317/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087169669098768708970048151613309906822215788275926486829237411459381677819639601945393423273102254968552504053349809901537784967367174896297636715314491991347342194081478972371496604808948359352382050876586653276030916501918041597709984564379911 (-444462580467696549/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081052729593062624904974921232849722148823981898063739041427210422654988284870888495565384231173181936141905416827441840576007904781542873647069166794851598216499622231499674424659195129827732735832628992587015352471830519711750738398066995233032 (-221790962373127637/62500000000000000:ℚ) true)))

private theorem p491_cap_checked : ∀ j,ClippedCapPowers.Valid (p491_model.capPower j) (p491_model.caps j) (3:ℚ) := by
  decide +kernel

private def p491_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤70) (j : Fin n) :
    Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p491_supportThrough32 : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p491_supportThrough64 : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p491_model.core.support (p491_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p491_supportThrough70 : ∀ j : Fin 6,((p491_model.core.support (p491_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 6,((p491_model.core.support (p491_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p491_support_checked : ∀ j,((p491_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p491_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p491_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p491_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p491_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h70 : j.val<70
  · let offset : Fin 6 := ⟨j.val-64,by omega⟩
    have atIndex : p491_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p491_supportThrough70 offset
    rwa [atIndex] at valid
  omega

private def p491_packedTree0 : ScopedClippedTree 70 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088978498248344318652396155874996878111267028424051293166040966167657548012427893708833274199493754979500390104311511150799168008816240870469329498086315904859796278376165033546572562176499813988054476364232461079925146639956063773827147277762689 (-444722998655985953/125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089895272092070848625783343496606319638148981038387634389743858137096327646750592051315481041894266383575733930466048833949663710679546547337579543289925102671990865621268659358602529441632234834025772371655983664896788973886585391140984599740674 (-889709976302236741/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087938366137608828089564487490928814188248495950967955095038535561255812938211570193601268302017532332616501137300328110161118508638937465195674857323073229081717233480481785358021645265002988973897723866687235869611821575984756924025194624712963 (-889146502013000187/250000000000000000:ℚ) true)))

private theorem p491_packedTree0OK : p491_packedTree0.check p491_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p491_packedTree1 : ScopedClippedTree 70 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089739485395496856989379639196533160625017858632007122554303920210488676143418112006724993581969993866210396638977297820309645336897709973419940472480359834884345622183288735156804657179526966632575127966368265307268012191174616164211283200843905 (-27802035159891401/7812500000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089893813463913586078032302275903288942994163889430031797116727292025638512182800391482171244819469973092463704796606194643055305341305996688546481221500623359158002883394637505623907469424186275403898177148253859216686450873599389768456961130754 (-889709567256295059/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088159686913531863075695154065975594355595580688607263151139017078039643980382321286432943393547001817314590015423634884543827963121153849819848311100543837069709323473608240921727652999194925227592896377164002043186856606042017152245905847353603 (-177842045167874229/50000000000000000:ℚ) true)))

private theorem p491_packedTree1OK : p491_packedTree1.check p491_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p491_packedTree2 : ScopedClippedTree 70 9 :=
  .split 1 false p491_packedTree0 p491_packedTree1

private theorem p491_packedTree2OK : p491_packedTree2.check p491_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree0OK,p491_packedTree1OK⟩

private def p491_packedTree3 : ScopedClippedTree 70 9 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089945620810425670264591869057310479502864828934639486041536311942820408673633282431838018890405903618363384110429298834823031755129315138497939810724515888459024616921488640943649604901096840706247037823600136144584472467453710307151126660898946 (-111215561403238091/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089798090991097932730076718855516268355542525375560211123274988008120689518239989367816535713635428044441725566530639714014920606542116658762011107279036217290929886042545065020090781242543133591112491419608916779910724761105733295372186356740226 (-444840998229614357/125000000000000000:ℚ) true))

private theorem p491_packedTree3OK : p491_packedTree3.check p491_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p491_packedTree4 : ScopedClippedTree 70 9 :=
  .split 0 true p491_packedTree2 p491_packedTree3

private theorem p491_packedTree4OK : p491_packedTree4.check p491_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree2OK,p491_packedTree3OK⟩

private def p491_packedTree5 : ScopedClippedTree 70 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083028180962665910389310282003024729674939208207033654015457176374847985980673411679066488052340629948253751279272453974271504977795641906681200569934695816699987819866965178927991197697590528953626873678355251204187480955307544171060932675936385 (-346770577779409049/97656250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082214370638677950922480084956325222212616829971176478062945797656041572358137669220001347312117305221167529793903471044459655208406904778423147990114293427888890488567995447220550497449115266626414866839786058556740043040776250702763819157901441 (-443749171422939699/125000000000000000:ℚ) true))

private theorem p491_packedTree5OK : p491_packedTree5.check p491_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p491_packedTree6 : ScopedClippedTree 70 9 :=
  .split 2 true p491_packedTree4 p491_packedTree5

private theorem p491_packedTree6OK : p491_packedTree6.check p491_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree4OK,p491_packedTree5OK⟩

private def p491_packedTree7 : ScopedClippedTree 70 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083731369969089656691802191469631568761377316336963911661634057198629237903940034751876720057451663145338013991504544495061151905729885780448411759302382531086144185240538375502701120101701593116037654518952366934520084618806329211024123027067010 (-887935150813699317/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087169669098768708970048151613309906822215788275926486829237411459381677819639601945393423273102254968552504053349809901537784967367174896297636715314491991347342194081478972371496604808948359352382050876586653276030916501918041597709984564379911 (-444462580467696549/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081052729593062624904974921232849722148823981898063739041427210422654988284870888495565384231173181936141905416827441840576007904781542873647069166794851598216499622231499674424659195129827732735832628992587015352471830519711750738398066995233032 (-221790962373127637/62500000000000000:ℚ) true))

private theorem p491_packedTree7OK : p491_packedTree7.check p491_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p491_packedTree8 : ScopedClippedTree 70 9 :=
  .split 1 true p491_packedTree6 p491_packedTree7

private theorem p491_packedTree8OK : p491_packedTree8.check p491_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p491_packedTree6OK,p491_packedTree7OK⟩

private theorem p491_tree_checked : p491_tree.check p491_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p491_tree=p491_packedTree8 from rfl]
  exact p491_packedTree8OK

private theorem p491_numeric300PositiveNoncyclic3d1To301d100Off21MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p491_model.core.parameters p X p491_model.core.orders p491_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p491_model.core.signs i (p491_model.core.orders i 0))
    (bank : p491_tree.BanksSound p491_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p491_model.core.orders p491_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p491_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p491_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p491_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p491_cap_checked,fun j => Fin.elim0 j⟩ ranges p491_tree bank p491_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Off21MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p491_model.core.parameters.k:ℝ) (p491_model.core.parameters.A:ℝ)
      (p491_model.core.parameters.d:ℝ) (pairOrbitRow P) p491_model.core.orders p491_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p491_model.core.orders p491_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p491_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p491_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p491_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p491_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p491_model.core.parameters.firstTail:ℝ)+(p491_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p491_model.core.signs i (p491_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p491_numeric300PositiveNoncyclic3d1To301d100Off21MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Off21MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Off21MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p493_supportWords : Array ℕ := #[998426547657448085213910257140522047734461864805230415671404589179546212487940269735568738451025646542861519099344979905769304445468652797433628527769945064955408216762973405025318405555649021405500027808680445805515240418848125894928362400236082732948631227134766278685523564220712222420833512258723617915764372879416183856195467247014077869825522015166827332981812320616673574212348247469739791684071995297830145,
  404682690956154676366058479823850052195164131834343922919721549566460577455353151167386290725806183377607953136935457871865560899710532151161775760322453593137840919165150685958159501474989700785430743663302270800456466779247073535151576595634292011052274269053103373466729734092008003917797495618822094772650777350928522448856156922190080652641362133180706187473665912629117600319530286472598582374389775971610589,
  133667420234132831465499064930701915222365654069245968917649796940932023454747402086927969543544992998769421518335976554325314058973542148918491485633842699]

private def p493_model : ClippedChartReplay 64 38 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p493_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p493_tree : ScopedClippedTree 38 8 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089378761442836815323514005030764469733408786968476002892366204375764474216260607031990903996025093247140379117053888719497112610281414738648062274653376953954718722290747846887705075906723407947386521490924843945331888311112502246633365368905858 (-222390321692466159/62500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087453971354764250076210596682703647729604331974333775574954918432716375638063661860268965381005175396583763650321128923983695464985653772683447742692927544117127532590560468243473435979992890229308624898760314942255776822736996754123986938818688 (-889007041283945811/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078614033548893709847384624506334887082248570968660041941744966247118567895947235976318211311107516800036957505729346651863551326453283470830535036922589282512831070493564899305718392109309160656219451004481382602212851334066743774297217716781184 (-865685198748387/244140625000000:ℚ) true))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090026418391561039819367937891426992018239286164394927298973761159438456005195123622388738947156047885498735195756600783752042148457321636003577655986439288378195897473304587747371502134327444557163488329364908325717318910561033540089289730715778 (-177949553153384427/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086086090706494444480709293380942376645912083816893144517060847304158646367881345034152096522220080995208329231175969399029519560979469906112854858108251511551207920232478547614296361017038245908235122642672320767717291220208675429577054133006464 (-222153294186020979/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083253122262049543380882048573056615323353179951107029598815682590822068157983054860681926785501754446453661584437125705817585664398451522847913938758846772142442905017450297871382693971766807299033880135058561792047739194029648757345744346484864 (-221949362483334429/62500000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076011372071696983484643083832788694946778819657770193307535914759723677120920030226973290472894357435448552585085540144880385656094010427366021691305514719424726016532812859355709165792691422479108873008863650517366171773934504153584199453421698 (-177142448393364687/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067632282622705170125461501346485629364274529680196760649845517991345592174434285118034122905228983544879804573765836985898208550689489491871628884124730893243686149613224030655860520236586170524947283863738149145286932822982477640447794493522050 (-441649776552588370221/125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081043144322315360112327513073368674918389124983779302579956372599928259129684751708843802333476395143748917953019133254469331813396092801842909296892697636926832222047483539295735994679545754556683800150813178857860507830430537169046356383416450 (-443580547504590981/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065730778491285200890628337934383381100179409247046804119596825977936592864270977703085597292082486693456682215205788817862621227222053892562892173379044298410227969437437623280435663758775516759827741212141725233779721200274030577150515609428098 (-882752031717790917/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072546140414972526028041923544708277840049998918546547853926555311467479672732805093830310667135449919127073054011941893482931647030916393879302200843992264710071755310928612992285142449016383245131630473482703323361584407039100088881311959715970 (-884714449344185705919/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3057387373338281102725286647845936152409061857043955841149103451349705088652838157597953145083357400641348788571480908973734714206130517374025499249345720379320173231080719263527382646031091399149853685471102582864885580572696841730567187576496256 (-110043701502575225007/31250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3068488601538702892010035318447269885360864401885446271343844765280262549096522276385525982686776774504227133481988566357835345768260026213184431970821770682816259175785460627711754661241819197304110566487565450595270267574293270750600103495278722 (-70683689534499192723/20000000000000000000:ℚ) true)))

private theorem p493_cap_checked : ∀ j,ClippedCapPowers.Valid (p493_model.capPower j) (p493_model.caps j) (3:ℚ) := by
  decide +kernel

private def p493_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p493_supportThrough32 : ∀ j : Fin 32,((p493_model.core.support (p493_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p493_model.core.support (p493_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p493_supportThrough38 : ∀ j : Fin 6,((p493_model.core.support (p493_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 6,((p493_model.core.support (p493_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p493_support_checked : ∀ j,((p493_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p493_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p493_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : p493_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p493_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private def p493_packedTree0 : ScopedClippedTree 38 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089378761442836815323514005030764469733408786968476002892366204375764474216260607031990903996025093247140379117053888719497112610281414738648062274653376953954718722290747846887705075906723407947386521490924843945331888311112502246633365368905858 (-222390321692466159/62500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087453971354764250076210596682703647729604331974333775574954918432716375638063661860268965381005175396583763650321128923983695464985653772683447742692927544117127532590560468243473435979992890229308624898760314942255776822736996754123986938818688 (-889007041283945811/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078614033548893709847384624506334887082248570968660041941744966247118567895947235976318211311107516800036957505729346651863551326453283470830535036922589282512831070493564899305718392109309160656219451004481382602212851334066743774297217716781184 (-865685198748387/244140625000000:ℚ) true)))

private theorem p493_packedTree0OK : p493_packedTree0.check p493_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p493_packedTree1 : ScopedClippedTree 38 8 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090026418391561039819367937891426992018239286164394927298973761159438456005195123622388738947156047885498735195756600783752042148457321636003577655986439288378195897473304587747371502134327444557163488329364908325717318910561033540089289730715778 (-177949553153384427/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086086090706494444480709293380942376645912083816893144517060847304158646367881345034152096522220080995208329231175969399029519560979469906112854858108251511551207920232478547614296361017038245908235122642672320767717291220208675429577054133006464 (-222153294186020979/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083253122262049543380882048573056615323353179951107029598815682590822068157983054860681926785501754446453661584437125705817585664398451522847913938758846772142442905017450297871382693971766807299033880135058561792047739194029648757345744346484864 (-221949362483334429/62500000000000000:ℚ) true)))

private theorem p493_packedTree1OK : p493_packedTree1.check p493_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p493_packedTree2 : ScopedClippedTree 38 8 :=
  .split 1 false p493_packedTree0 p493_packedTree1

private theorem p493_packedTree2OK : p493_packedTree2.check p493_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree0OK,p493_packedTree1OK⟩

private def p493_packedTree3 : ScopedClippedTree 38 8 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076011372071696983484643083832788694946778819657770193307535914759723677120920030226973290472894357435448552585085540144880385656094010427366021691305514719424726016532812859355709165792691422479108873008863650517366171773934504153584199453421698 (-177142448393364687/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067632282622705170125461501346485629364274529680196760649845517991345592174434285118034122905228983544879804573765836985898208550689489491871628884124730893243686149613224030655860520236586170524947283863738149145286932822982477640447794493522050 (-441649776552588370221/125000000000000000000:ℚ) true))

private theorem p493_packedTree3OK : p493_packedTree3.check p493_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p493_packedTree4 : ScopedClippedTree 38 8 :=
  .split 0 true p493_packedTree2 p493_packedTree3

private theorem p493_packedTree4OK : p493_packedTree4.check p493_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree2OK,p493_packedTree3OK⟩

private def p493_packedTree5 : ScopedClippedTree 38 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081043144322315360112327513073368674918389124983779302579956372599928259129684751708843802333476395143748917953019133254469331813396092801842909296892697636926832222047483539295735994679545754556683800150813178857860507830430537169046356383416450 (-443580547504590981/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065730778491285200890628337934383381100179409247046804119596825977936592864270977703085597292082486693456682215205788817862621227222053892562892173379044298410227969437437623280435663758775516759827741212141725233779721200274030577150515609428098 (-882752031717790917/250000000000000000:ℚ) true))

private theorem p493_packedTree5OK : p493_packedTree5.check p493_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p493_packedTree6 : ScopedClippedTree 38 8 :=
  .split 2 true p493_packedTree4 p493_packedTree5

private theorem p493_packedTree6OK : p493_packedTree6.check p493_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree4OK,p493_packedTree5OK⟩

private def p493_packedTree7 : ScopedClippedTree 38 8 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3072546140414972526028041923544708277840049998918546547853926555311467479672732805093830310667135449919127073054011941893482931647030916393879302200843992264710071755310928612992285142449016383245131630473482703323361584407039100088881311959715970 (-884714449344185705919/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3057387373338281102725286647845936152409061857043955841149103451349705088652838157597953145083357400641348788571480908973734714206130517374025499249345720379320173231080719263527382646031091399149853685471102582864885580572696841730567187576496256 (-110043701502575225007/31250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3068488601538702892010035318447269885360864401885446271343844765280262549096522276385525982686776774504227133481988566357835345768260026213184431970821770682816259175785460627711754661241819197304110566487565450595270267574293270750600103495278722 (-70683689534499192723/20000000000000000000:ℚ) true))

private theorem p493_packedTree7OK : p493_packedTree7.check p493_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p493_packedTree8 : ScopedClippedTree 38 8 :=
  .split 1 true p493_packedTree6 p493_packedTree7

private theorem p493_packedTree8OK : p493_packedTree8.check p493_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p493_packedTree6OK,p493_packedTree7OK⟩

private theorem p493_tree_checked : p493_tree.check p493_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p493_tree=p493_packedTree8 from rfl]
  exact p493_packedTree8OK

private theorem p493_numeric300PositiveNoncyclic3d1To301d100Diag2MinTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p493_model.core.parameters p X p493_model.core.orders p493_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p493_model.core.signs i (p493_model.core.orders i 0))
    (bank : p493_tree.BanksSound p493_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p493_model.core.orders p493_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p493_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p493_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p493_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p493_cap_checked,fun j => Fin.elim0 j⟩ ranges p493_tree bank p493_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Diag2MinTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p493_model.core.parameters.k:ℝ) (p493_model.core.parameters.A:ℝ)
      (p493_model.core.parameters.d:ℝ) (pairOrbitRow P) p493_model.core.orders p493_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p493_model.core.orders p493_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p493_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p493_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p493_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p493_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p493_model.core.parameters.firstTail:ℝ)+(p493_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p493_model.core.signs i (p493_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p493_numeric300PositiveNoncyclic3d1To301d100Diag2MinTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 2 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Diag2MinCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Diag2MinTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p495_supportWords : Array ℕ := #[889986999881133260187408065717729524026024352450945140452183221826584663687590834769877840650026893606466420550219347194636860375513395169459461305269668981389295023204531955949968869205328680159356026910838411351094273943178363847933143905293619468314369654169924254614553013658101949087501146954586676834258767420437818168367197246085224585222006603408241935594579796518393875820134455788094817238989638075487489,
  20757109666364536534320727438876712352951973141706720874016989449536955414874206703018160452330574724562]

private def p495_model : ClippedChartReplay 64 20 9 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p495_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11312456349/312500000000:ℚ),(-1289836383/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980657372841/5000000000000:ℚ),(11312456349/312500000000:ℚ),(804918093/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(11312456349/312500000000:ℚ),(44846310339/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9922907780087/10000000000000:ℚ),(41799201311/625000000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p495_tree : ScopedClippedTree 20 9 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084394550888915818346019550943020773555808941895921501743570302487287421706400186757491023166358575931346497700076001479272185846910125691255447469291207918526098939172674150522619013366459414458501904341224178361953995184909260083500418195820675 (-888126128623311299/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082446370656465893194638764403686556662355516417829683051641210743658125960764470071224629668284145331325897094428595720822216148993008427511434111705607207219733913800978088743793868427674720311088868458197921500496156152012252795502400688513152 (-88756514221926551/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081021134665300458215196539198829394792750925786742641687279223815307741593901088992324107886148564383890406811139514773582114155432597580639960678357940316345871872412273837069915072769111713822711857851173829413739947894572190469596731188748416 (-221788688674164741/62500000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084448337802212556137234211356391535272271262903723876133521711792022618272780136514815694759522068959646489977583989614968533613134874029492896848532674349355510244580595005566583136070597459688007647866343779599581801364483404874159591875293315 (-444070801630683543663/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082468328219617915532143421725847706159294421078791597465106244691356120403196764788935011723734628375732971931946067222217300933624071845043505665119047952437056612789002049108755292707920689375628867045397661948475689668850617048535240168145024 (-887571455550284639/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081254124466480615259702612724088745702919112194412131724453996589174798742331911845418122761248109905611036403848179190998103877919085616282597656455800680728879136548224506527913567194153808401253564473921313562095599037919978615850314605342851 (-443610922796463621/125000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084763948469724938970466851654393917242896234223550489903218686660518503912304726962025399658738544035774514513773395496263992332469190821778431181811623666225816911863253140908590907279526820790053174453956037763255005837309641374564204132827397 (-444116243954835519/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084866964083326532291291288148030136449415703855607184364144035345913178777596490639198805002731835680313991679697041590790756414840164287739016799765898574926132018154998025061395296703814666791426321611731557712480223731015086778108458212131077 (-444131065987538381/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078833218476443256668383070740823121247617633131079399193457976090449252351709151785132165352636600904375937803312139311095050656104590649460838326689498836497702158247725684993287531789426465613937245067635262724987000492211823487705284516708483 (-443262381125448901/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081777615693324476445595111916089193276434149248546770305704214856659345664863253961490392884135423165293545412964770143842950217318298880054738271607227321569497783426796669807602665495533744137196973788706858775241692666244663918523515512160517 (-887372582859988373/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086353149893917649306529098627394344178821768585524916622042253258568802503109872254891701318459516541819153160199062796522299225683602252605280232662376964976946287052480384310581227414302209423095814278199289617941381574636444014629731783270529 (-222172514654399767809/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087343714694239459954625310802895549075068045382587506773931842056873787034564973303719177358404558569894116879265618218170979772849164174591601150042707375751020960187208001471107009584256765163099857036359785653015709794374916868277745868472583 (-22224382443429063287/6250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087666852924920494637946532435793374893983226557514405213883668037574318643839969996320232551023806851884836243158120977224442496049577218009568388409118544331505478847573394564327066287803737295107981318904353069952212589073024438880067199566088 (-222267081339961569/62500000000000000:ℚ) true)))

private theorem p495_cap_checked : ∀ j,ClippedCapPowers.Valid (p495_model.capPower j) (p495_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem p495_support_checked : ∀ j,((p495_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 20,((p495_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p495_packedTree0 : ScopedClippedTree 20 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084394550888915818346019550943020773555808941895921501743570302487287421706400186757491023166358575931346497700076001479272185846910125691255447469291207918526098939172674150522619013366459414458501904341224178361953995184909260083500418195820675 (-888126128623311299/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082446370656465893194638764403686556662355516417829683051641210743658125960764470071224629668284145331325897094428595720822216148993008427511434111705607207219733913800978088743793868427674720311088868458197921500496156152012252795502400688513152 (-88756514221926551/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081021134665300458215196539198829394792750925786742641687279223815307741593901088992324107886148564383890406811139514773582114155432597580639960678357940316345871872412273837069915072769111713822711857851173829413739947894572190469596731188748416 (-221788688674164741/62500000000000000:ℚ) true)))

private theorem p495_packedTree0OK : p495_packedTree0.check p495_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p495_packedTree1 : ScopedClippedTree 20 9 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084448337802212556137234211356391535272271262903723876133521711792022618272780136514815694759522068959646489977583989614968533613134874029492896848532674349355510244580595005566583136070597459688007647866343779599581801364483404874159591875293315 (-444070801630683543663/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082468328219617915532143421725847706159294421078791597465106244691356120403196764788935011723734628375732971931946067222217300933624071845043505665119047952437056612789002049108755292707920689375628867045397661948475689668850617048535240168145024 (-887571455550284639/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081254124466480615259702612724088745702919112194412131724453996589174798742331911845418122761248109905611036403848179190998103877919085616282597656455800680728879136548224506527913567194153808401253564473921313562095599037919978615850314605342851 (-443610922796463621/125000000000000000:ℚ) true)))

private theorem p495_packedTree1OK : p495_packedTree1.check p495_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p495_packedTree2 : ScopedClippedTree 20 9 :=
  .split 1 false p495_packedTree0 p495_packedTree1

private theorem p495_packedTree2OK : p495_packedTree2.check p495_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p495_packedTree0OK,p495_packedTree1OK⟩

private def p495_packedTree3 : ScopedClippedTree 20 9 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084763948469724938970466851654393917242896234223550489903218686660518503912304726962025399658738544035774514513773395496263992332469190821778431181811623666225816911863253140908590907279526820790053174453956037763255005837309641374564204132827397 (-444116243954835519/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084866964083326532291291288148030136449415703855607184364144035345913178777596490639198805002731835680313991679697041590790756414840164287739016799765898574926132018154998025061395296703814666791426321611731557712480223731015086778108458212131077 (-444131065987538381/125000000000000000:ℚ) true))

private theorem p495_packedTree3OK : p495_packedTree3.check p495_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p495_packedTree4 : ScopedClippedTree 20 9 :=
  .split 0 true p495_packedTree2 p495_packedTree3

private theorem p495_packedTree4OK : p495_packedTree4.check p495_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p495_packedTree2OK,p495_packedTree3OK⟩

private def p495_packedTree5 : ScopedClippedTree 20 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078833218476443256668383070740823121247617633131079399193457976090449252351709151785132165352636600904375937803312139311095050656104590649460838326689498836497702158247725684993287531789426465613937245067635262724987000492211823487705284516708483 (-443262381125448901/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081777615693324476445595111916089193276434149248546770305704214856659345664863253961490392884135423165293545412964770143842950217318298880054738271607227321569497783426796669807602665495533744137196973788706858775241692666244663918523515512160517 (-887372582859988373/250000000000000000:ℚ) true))

private theorem p495_packedTree5OK : p495_packedTree5.check p495_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p495_packedTree6 : ScopedClippedTree 20 9 :=
  .split 2 true p495_packedTree4 p495_packedTree5

private theorem p495_packedTree6OK : p495_packedTree6.check p495_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p495_packedTree4OK,p495_packedTree5OK⟩

private def p495_packedTree7 : ScopedClippedTree 20 9 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3086353149893917649306529098627394344178821768585524916622042253258568802503109872254891701318459516541819153160199062796522299225683602252605280232662376964976946287052480384310581227414302209423095814278199289617941381574636444014629731783270529 (-222172514654399767809/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087343714694239459954625310802895549075068045382587506773931842056873787034564973303719177358404558569894116879265618218170979772849164174591601150042707375751020960187208001471107009584256765163099857036359785653015709794374916868277745868472583 (-22224382443429063287/6250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087666852924920494637946532435793374893983226557514405213883668037574318643839969996320232551023806851884836243158120977224442496049577218009568388409118544331505478847573394564327066287803737295107981318904353069952212589073024438880067199566088 (-222267081339961569/62500000000000000:ℚ) true))

private theorem p495_packedTree7OK : p495_packedTree7.check p495_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p495_packedTree8 : ScopedClippedTree 20 9 :=
  .split 1 true p495_packedTree6 p495_packedTree7

private theorem p495_packedTree8OK : p495_packedTree8.check p495_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p495_packedTree6OK,p495_packedTree7OK⟩

private theorem p495_tree_checked : p495_tree.check p495_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  rw [show p495_tree=p495_packedTree8 from rfl]
  exact p495_packedTree8OK

private theorem p495_numeric300PositiveNoncyclic3d1To301d100Diag2MaxTagkeicgckaeiGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p495_model.core.parameters p X p495_model.core.orders p495_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p495_model.core.signs i (p495_model.core.orders i 0))
    (bank : p495_tree.BanksSound p495_model p X (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false))
    (ranges : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains X p495_model.core.orders p495_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p495_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p495_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p495_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p495_cap_checked,fun j => Fin.elim0 j⟩ ranges p495_tree bank p495_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100Diag2MaxTagkeicgckaeiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p495_model.core.parameters.k:ℝ) (p495_model.core.parameters.A:ℝ)
      (p495_model.core.parameters.d:ℝ) (pairOrbitRow P) p495_model.core.orders p495_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 2+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) p495_model.core.orders p495_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p495_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p495_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p495_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p495_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p495_model.core.parameters.firstTail:ℝ)+(p495_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p495_model.core.signs i (p495_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p495_numeric300PositiveNoncyclic3d1To301d100Diag2MaxTagkeicgckaeiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 2 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 2 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic3d1To301d100Diag2MaxCoverTagkeicgckaei {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 2+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic3d1To301d100Diag2MaxTagkeicgckaeiGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (confined : (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 2+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have boff20_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off20MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff20_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off20MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off21MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Off21MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag2_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 2+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Diag2MinCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag2_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 2+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic3d1To301d100Diag2MaxCoverTagkeicgckaei P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨boff20_min, boff20_max, boff21_min, boff21_max, bdiag2_min, bdiag2_max⟩

#print axioms solution
